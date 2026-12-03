/* ---------- обменная куча, каналы и имена (PROCESSES.md, разделы 3, 4, 7.1) ----------
   Общая часть рантайма процессов (okcproc.c) и пускача (okcsys.c).

   Обменная куча -- область адресов вне сборщика мусора (ссылок в кучу процесса в ней нет,
   X-2). Если процессы запущены пускачом okcsys, область -- общая память (memfd), отображённая
   во всех процессах по одному адресу XBASE: линейные указатели и концы каналов переходят
   между процессами без копирования, как в Singularity. Иначе область частная.

   Блок -- заголовок XHead и данные; размер блока -- степень двойки (класс), свободные блоки
   класса -- в списке. Блоки идут подряд, поэтому область обходится по заголовкам. Объект
   самоописывающий: заголовок хранит номер раскладки ссылок (таблица в области; копия
   описателя @okc.layout.T из IR) и число элементов, поэтому освободить объект со всем, чем он
   владеет, может рантайм любого образа и пускач, не зная типов программы. У объекта и у
   конца канала есть владелец -- номер процесса (TRANSIT -- в очереди канала или имени): send
   передаёт сообщение со всем содержимым каналу, receive -- получателю. Когда процесс
   кончается (K-4), пускач освобождает его объекты и закрывает его концы (x_reclaim).

   Канал -- блок с двумя концами end[0] (клиент) и end[1] (сервер); значение конца -- адрес
   end[k]. q[k] -- очередь сообщений, посланных стороной k; next -- копия таблицы переходов
   контракта, state -- состояние автомата (K-15), fp -- отпечаток контракта (N-7). Канал
   освобождается, когда закрыты оба конца, вместе с сообщениями в очередях.

   Все операции над областью -- под одной блокировкой (futex в области). Ждущая задача
   записана в конце как (процесс, задача); задачу другого процесса будит x_wake_proc: счётчик
   wake процесса и FUTEX_WAKE. */

#include <unistd.h>
#include <sys/syscall.h>
#include <linux/futex.h>

#ifndef XREGION                          /* замер под valgrind задаёт меньший (bench.sh) */
#define XREGION (64L << 30)              /* резерв адресов области */
#endif
#define XBASE ((char *) 0x300000000000L) /* адрес общей области во всех процессах */
#define XMINCLS 5                        /* наименьший блок -- 32 байта */
#define XMAXCLS 40
#define XLAYOUTS 4096
#define XNAMELEN 120
#define XPROCS 64
#define QUEUE_CAP 16
#define TRANSIT (-1)                     /* владелец: очередь канала или имени */

enum { XFREE = 0, XOBJ = 1, XCHAN = 2, XNAME = 3, XMETA = 4 };

typedef struct XHead {
  unsigned char cls, kind;
  unsigned short pad;
  int owner;                   /* у XOBJ: процесс-владелец или TRANSIT */
  unsigned layout, count;      /* у XOBJ: раскладка и число элементов */
} XHead;

typedef struct XLayout { int esize, lead, np, ne; int off[]; } XLayout;
/* описатель раскладки в IR: { кэш (номер + 1), размер элемента, заголовок, np, ne, смещения } */
typedef struct XLayoutIR { int cache, esize, lead, np, ne; int off[]; } XLayoutIR;

typedef struct Contract {      /* описатель контракта из IR */
  int nstates, nmsgs;
  const int *next;             /* next[s * nmsgs + m]: целевое состояние + 1 или 0 */
  long fp;                     /* отпечаток (N-7) */
} Contract;

struct Chan;
typedef struct End {
  struct Chan *ch;
  int side, open, owner;
  int wproc;                   /* ждущая задача: её процесс */
  void *wtask;                 /* и сама задача (адрес в том процессе) или NULL */
} End;

typedef struct Msg { int idx; void *p; } Msg;

typedef struct Chan {
  long fp;
  int nstates, nmsgs, state;
  End end[2];
  Msg q[2][QUEUE_CAP];
  int head[2], count[2];
  int fcode, fline;            /* V-6: сервер закрыл канал, потому что клиент нарушил */
  char fmod[32];               /* предусловие code в строке line модуля mod */
  int next[];
} Chan;

typedef struct Name {          /* K-9, K-10: имя пространства имён */
  struct Name *next;
  long fp;                     /* отпечаток контракта; 0 -- ещё не известен */
  int server;                  /* процесс, обслуживающий имя; 0 -- никто */
  int wproc;                   /* ждущий accept: процесс и задача */
  void *wtask;
  unsigned long cwait;         /* процессы, ждущие места в очереди connect */
  End *pending[QUEUE_CAP];     /* серверные концы новых разговоров */
  int count;
  int heir;                    /* D-5: процесс, который заберёт имя у сервера; 0 -- нет */
  void *hand;                  /* переданное наследнику: состояние и концы клиентов */
  char text[XNAMELEN + 1];
} Name;

typedef struct XProc {
  int pid;                     /* процесс ОС */
  int live, sleeping, deadlock;
  int idle, stop;              /* сервис ждёт запросов; пускач велит ему закончиться */
  unsigned wake, seen;         /* счётчик пробуждений (futex) и его значение перед сном */
} XProc;

typedef struct XSys {
  char *base, *top, *end;
  int lock, lock_owner;        /* блокировка (futex) и номер держащего процесса */
  unsigned event;              /* пускач ждёт на нём (futex) */
  int multi;                   /* процессы запущены пускачом */
  int nprocs;
  XProc procs[XPROCS + 1];     /* 1 .. nprocs */
  XHead *free[XMAXCLS + 1];
  int nlayouts;
  XLayout *layouts[XLAYOUTS];
  Name *names;
  long live;                   /* живые объекты (OKC_XSTAT) */
} XSys;

static XSys *xs;
static int me;                              /* номер этого процесса; 0 -- пускач */
static void (*x_local_wake)(void *task);    /* разбудить задачу этого процесса */
static void (*x_local_all)(void);           /* разбудить все ждущие задачи этого процесса */

static long futex(void *a, int op, unsigned v) {
  return syscall(SYS_futex, a, op, v, NULL, NULL, 0);
}

static void x_lock(void) {
  int c = 0;
  if (!__atomic_compare_exchange_n(&xs->lock, &c, 1, 0, __ATOMIC_ACQUIRE, __ATOMIC_RELAXED)) {
    if (c != 2) c = __atomic_exchange_n(&xs->lock, 2, __ATOMIC_ACQUIRE);
    while (c != 0) {
      futex(&xs->lock, FUTEX_WAIT, 2);
      c = __atomic_exchange_n(&xs->lock, 2, __ATOMIC_ACQUIRE);
    }
  }
  xs->lock_owner = me;
}

static void x_unlock(void) {
  xs->lock_owner = -1;
  if (__atomic_exchange_n(&xs->lock, 0, __ATOMIC_RELEASE) == 2) futex(&xs->lock, FUTEX_WAKE, 1);
}

/* Перед ловушкой: отпустить блокировку, если её держит этот процесс. */
static void x_trap_unlock(void) {
  if (xs != NULL && xs->lock != 0 && xs->lock_owner == me) x_unlock();
}

/* Сообщить пускачу о событии (процесс заснул). */
static void x_event(void) {
  __atomic_add_fetch(&xs->event, 1, __ATOMIC_SEQ_CST);
  futex(&xs->event, FUTEX_WAKE, 1);
}

/* Разбудить все ждущие задачи процесса k. */
static void x_wake_proc(int k) {
  if (k <= 0) return;
  if (k == me) { if (x_local_all) x_local_all(); return; }
  __atomic_add_fetch(&xs->procs[k].wake, 1, __ATOMIC_SEQ_CST);
  futex(&xs->procs[k].wake, FUTEX_WAKE, 1);
}

static void x_wake(int proc, void *task) {
  if (task == NULL) return;
  if (proc == me) x_local_wake(task); else x_wake_proc(proc);
}

static void x_setup(char *b, int multi) {
  xs = (XSys *) b;
  xs->base = b; xs->end = b + XREGION;
  xs->top = b + ((sizeof(XSys) + 15) & ~15L);
  xs->lock_owner = -1; xs->multi = multi;
}

static XHead *x_alloc(long size, int kind) {
  int c = XMINCLS;
  XHead *h;
  while (c < XMAXCLS && (1L << c) < size + (long) sizeof(XHead)) c++;
  if ((1L << c) < size + (long) sizeof(XHead)) okc_trap(7, 0, "", 0);
  if ((h = xs->free[c]) != NULL) xs->free[c] = *(XHead **) (h + 1);
  else {
    if (xs->top + (1L << c) > xs->end) okc_trap(7, 0, "", 0);
    h = (XHead *) xs->top; xs->top += 1L << c;
  }
  memset(h, 0, 1L << c);
  h->cls = c; h->kind = kind; h->owner = me;
  return h;
}

static void x_release(XHead *h) {
  if (h->kind == XOBJ) xs->live--;
  h->kind = XFREE;
  *(XHead **) (h + 1) = xs->free[h->cls]; xs->free[h->cls] = h;
}

static int x_intern(XLayoutIR *d) {
  int n = d->np + d->ne;
  XLayout *l;
  for (int i = 0; i < xs->nlayouts; i++) {
    l = xs->layouts[i];
    if (l->esize == d->esize && l->lead == d->lead && l->np == d->np && l->ne == d->ne
        && memcmp(l->off, d->off, n * sizeof(int)) == 0) return i;
  }
  if (xs->nlayouts == XLAYOUTS) okc_trap(7, 0, "", 0);
  l = (XLayout *) (x_alloc(sizeof(XLayout) + n * sizeof(int), XMETA) + 1);
  l->esize = d->esize; l->lead = d->lead; l->np = d->np; l->ne = d->ne;
  memcpy(l->off, d->off, n * sizeof(int));
  xs->layouts[xs->nlayouts] = l;
  return xs->nlayouts++;
}

/* Стек обхода объектов (не рекурсия: список из миллиона узлов -- цикл). */
static void **x_stack;
static long x_sp, x_cap;

static void x_push(void *p) {
  if (p == NULL) return;
  if (x_sp == x_cap) {
    x_cap = x_cap ? 2 * x_cap : 1024;
    x_stack = realloc(x_stack, x_cap * sizeof(void *));
    if (x_stack == NULL) okc_trap(7, 0, "", 0);
  }
  x_stack[x_sp++] = p;
}

static void x_close(End *x);

/* Обойти объект p и всё, чем он владеет: free -- освободить (концы закрыть), иначе сделать
   владельцем owner. */
static void x_walk(void *p, int free, int owner) {
  long base = x_sp;
  x_push(p);
  while (x_sp > base) {
    char *q = x_stack[--x_sp], *el;
    XHead *h = (XHead *) q - 1;
    XLayout *l = xs->layouts[h->layout];
    el = q + l->lead;
    for (unsigned i = 0; i < h->count; i++, el += l->esize) {
      for (int k = 0; k < l->np; k++) x_push(*(void **) (el + l->off[k]));
      for (int k = 0; k < l->ne; k++) {
        End *e = *(End **) (el + l->off[l->np + k]);
        if (e == NULL) continue;
        if (free) x_close(e); else e->owner = owner;
      }
    }
    if (free) x_release(h); else h->owner = owner;
  }
}

static void x_close(End *x) {
  Chan *ch;
  End *y;
  if (x == NULL || !x->open) return;
  ch = x->ch; y = &ch->end[1 - x->side];
  x->open = 0; x->wtask = NULL;
  x_wake(y->wproc, y->wtask);
  if (!y->open) {
    for (int d = 0; d < 2; d++)
      for (int k = 0; k < ch->count[d]; k++)
        x_walk(ch->q[d][(ch->head[d] + k) % QUEUE_CAP].p, 1, 0);
    x_release((XHead *) ch - 1);
  }
}

static Chan *x_channel(const Contract *c) {
  long n = (long) c->nstates * c->nmsgs;
  Chan *ch = (Chan *) (x_alloc(sizeof(Chan) + n * sizeof(int), XCHAN) + 1);
  ch->fp = c->fp; ch->nstates = c->nstates; ch->nmsgs = c->nmsgs;
  memcpy(ch->next, c->next, n * sizeof(int));
  for (int k = 0; k < 2; k++) {
    ch->end[k].ch = ch; ch->end[k].side = k; ch->end[k].open = 1; ch->end[k].owner = me;
  }
  return ch;
}

static Name *x_name(const char *s, long k, int make) {
  Name *x;
  if (k > XNAMELEN) k = XNAMELEN;
  for (x = xs->names; x; x = x->next)
    if ((long) strlen(x->text) == k && memcmp(x->text, s, k) == 0) return x;
  if (!make) return NULL;
  x = (Name *) (x_alloc(sizeof(Name), XNAME) + 1);
  memcpy(x->text, s, k);
  x->next = xs->names; xs->names = x;
  return x;
}

/* Разбудить процессы, ждущие места в очереди имени x. */
static void x_name_room(Name *x) {
  unsigned long m = x->cwait;
  x->cwait = 0;
  for (int k = 1; k <= XPROCS && m; k++, m >>= 1)
    if (m & 1) x_wake_proc(k);
}

/* K-4: процесс k закончился -- освободить его объекты, закрыть его концы, снять его имена. */
static void x_reclaim(int k) {
  char *b = xs->base + ((sizeof(XSys) + 15) & ~15L);
  for (; b < xs->top; b += 1L << ((XHead *) b)->cls) {
    XHead *h = (XHead *) b;
    if (h->kind == XOBJ && h->owner == k) x_release(h);
    else if (h->kind == XCHAN) {
      Chan *ch = (Chan *) (h + 1);
      for (int s = 0; s < 2; s++)
        if (h->kind == XCHAN && ch->end[s].open && ch->end[s].owner == k) x_close(&ch->end[s]);
    } else if (h->kind == XNAME) {
      Name *x = (Name *) (h + 1);
      x->cwait &= ~(1UL << (k - 1));
      if (x->wproc == k) x->wtask = NULL;
      if (x->heir == k) x->heir = 0;
      if (x->server == k) {
        x->server = 0;
        x_wake_proc(x->heir);   /* наследник примет имя без состояния */
        for (int i = 0; i < x->count; i++) x_close(x->pending[i]);
        x->count = 0;
        x_name_room(x);
      }
    }
  }
}
