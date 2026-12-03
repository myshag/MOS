/* ---------- обменная куча (PROCESSES.md, раздел 3) ----------
   Объекты обменной кучи лежат в отдельной области вне сборщика мусора (ссылок в кучу
   процесса в них нет, X-2). Блок -- заголовок XHead и данные; размер блока -- степень двойки
   (класс), свободные блоки класса -- в списке. Блоки идут в области подряд, поэтому область
   можно обойти по заголовкам. Объект самоописывающий: заголовок хранит номер раскладки
   ссылок (таблица в области; копия описателя @okc.layout.T из IR) и число элементов, поэтому
   освободить объект со всем, чем он владеет, может рантайм любого образа, не зная его типов.
   Канал и имя -- тоже блоки области. */

#define XREGION (64L << 30)          /* резерв адресов области */
#define XMINCLS 5                    /* наименьший блок -- 32 байта */
#define XMAXCLS 40
#define XLAYOUTS 4096
#define XNAMELEN 120

enum { XFREE = 0, XOBJ = 1, XCHAN = 2, XNAME = 3, XMETA = 4 };

typedef struct XHead {
  unsigned char cls, kind;
  unsigned short pad;
  int owner;                   /* процесс-владелец (шаг 3б) */
  unsigned layout, count;      /* у XOBJ: раскладка и число элементов */
} XHead;

typedef struct XLayout { int esize, lead, np, ne; int off[]; } XLayout;
/* описатель раскладки в IR: { кэш (номер + 1), размер элемента, заголовок, np, ne, смещения } */
typedef struct XLayoutIR { int cache, esize, lead, np, ne; int off[]; } XLayoutIR;

struct Name;
typedef struct XSys {
  char *base, *top, *end;
  XHead *free[XMAXCLS + 1];
  int nlayouts;
  XLayout *layouts[XLAYOUTS];
  struct Name *names;
  long live;                   /* занятые блоки XOBJ (для отладки: OKC_XSTAT) */
} XSys;

static XSys *xs;

static void x_init(void) {
  char *b = mmap(NULL, XREGION, PROT_READ | PROT_WRITE,
    MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
  if (b == MAP_FAILED) okc_trap(7, 0, "", 0);
  xs = (XSys *) b;
  xs->base = b; xs->end = b + XREGION;
  xs->top = b + ((sizeof(XSys) + 15) & ~15L);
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
  h->cls = c; h->kind = kind;
  return h;
}

static void x_release(XHead *h) {
  if (h->kind == XOBJ) xs->live--;
  h->kind = XFREE;
  *(XHead **) (h + 1) = xs->free[h->cls]; xs->free[h->cls] = h;
}

static int x_intern(XLayoutIR *d) {
  int n = d->np + d->ne;
  for (int i = 0; i < xs->nlayouts; i++) {
    XLayout *l = xs->layouts[i];
    if (l->esize == d->esize && l->lead == d->lead && l->np == d->np && l->ne == d->ne
        && memcmp(l->off, d->off, n * sizeof(int)) == 0) return i;
  }
  if (xs->nlayouts == XLAYOUTS) okc_trap(7, 0, "", 0);
  XLayout *l = (XLayout *) (x_alloc(sizeof(XLayout) + n * sizeof(int), XMETA) + 1);
  l->esize = d->esize; l->lead = d->lead; l->np = d->np; l->ne = d->ne;
  memcpy(l->off, d->off, n * sizeof(int));
  xs->layouts[xs->nlayouts] = l;
  return xs->nlayouts++;
}

/* Новый обнулённый объект обменной кучи из size байт с раскладкой d. */
void *okc_xnew(long size, XLayoutIR *d) {
  XHead *h;
  if (d->cache == 0) d->cache = x_intern(d) + 1;
  h = x_alloc(size, XOBJ);
  h->layout = d->cache - 1;
  h->count = d->esize > 0 && size > d->lead ? (size - d->lead) / d->esize : 0;
  xs->live++;
  return h + 1;
}

/* Стек обхода (не рекурсия: список из миллиона узлов -- цикл). */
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

void okc_close(void *e);

/* Освободить объект p со всем, чем он владеет; концы каналов в нём закрыть. */
void okc_dispose(void *p) {
  long base = x_sp;
  x_push(p);
  while (x_sp > base) {
    char *q = x_stack[--x_sp], *el;
    XHead *h = (XHead *) q - 1;
    XLayout *l = xs->layouts[h->layout];
    el = q + l->lead;
    for (unsigned i = 0; i < h->count; i++, el += l->esize) {
      for (int k = 0; k < l->np; k++) x_push(*(void **) (el + l->off[k]));
      for (int k = 0; k < l->ne; k++) okc_close(*(void **) (el + l->off[l->np + k]));
    }
    x_release(h);
  }
}

/* ---------- задачи и каналы (PROCESSES.md, раздел 4) ----------
   Задача -- контекст ucontext со своим стеком (mmap). Задачи переключаются только в
   блокирующих операциях (K-2). Сборщик мусора просматривает стек текущей задачи (дно
   сообщается GC_set_stackbottom), а стеки остальных задач -- как корни: при уходе с задачи
   её занятая часть стека регистрируется GC_add_roots, при возвращении снимается.
   Структуры задач -- в несобираемой памяти сборщика: так видны сохранённые регистры.
   Канал -- два конца end[0] (клиент) и end[1] (сервер); значение конца -- адрес end[k].
   q[k] -- очередь сообщений, посланных стороной k. Состояние автомата контракта (K-15)
   меняет send. Канал -- блок обменной кучи с копией таблицы переходов контракта; он
   освобождается, когда закрыты оба конца, вместе с сообщениями, оставшимися в очередях. */

#define TASK_STACK (8L << 20)
#define QUEUE_CAP 16
#define RED_ZONE 256

typedef struct Contract {      /* описатель контракта из IR */
  int nstates, nmsgs;
  const int *next;            /* next[s * nmsgs + m]: целевое состояние + 1 или 0 */
} Contract;

typedef struct Task {
  ucontext_t ctx;
  char *lo, *hi;              /* занятая часть стека задачи, когда она не выполняется */
  char *stack;                /* NULL у главной задачи */
  void (*fn)(void *);
  void *env;
  struct Task *next;          /* в очереди готовых */
  struct Task *all;           /* в списке всех незакончившихся задач */
  const char *mod;            /* где задача ждёт (для сообщения о взаимной блокировке) */
  int line;
  int ready;
} Task;

struct Chan;
typedef struct End { struct Chan *ch; int side, open; Task *waiter; } End;
typedef struct Msg { int idx; void *p; } Msg;
typedef struct Chan {
  const Contract *c;          /* описатель (для connect, до шага 3б) */
  int nmsgs, state;
  End end[2];
  Msg q[2][QUEUE_CAP];
  int head[2], count[2];
  int next[];                 /* копия таблицы переходов контракта */
} Chan;

static Task *task_cur, *task_ready, *task_last, *task_dead, *task_main, *task_all;
static int task_live;          /* задачи, кроме главной, которые ещё не закончились */
static int main_joining;

static void ready_push(Task *t) {
  if (t->ready) return;
  t->ready = 1; t->next = NULL;
  if (task_last) task_last->next = t; else task_ready = t;
  task_last = t;
}

static Task *ready_pop(void) {
  Task *t = task_ready;
  if (t) { task_ready = t->next; if (!task_ready) task_last = NULL; t->ready = 0; }
  return t;
}

/* Освободить закончившуюся задачу (уже не на её стеке). */
static void task_reap(void) {
  if (task_dead && task_dead != task_cur) {
    munmap(task_dead->stack, TASK_STACK); GC_free(task_dead); task_dead = NULL;
  }
}

/* Переключиться с текущей задачи на n; текущая продолжится, когда на неё переключатся. */
static void task_switch(Task *n) {
  Task *p = task_cur;
  char here;
  struct GC_stack_base sb;
  if (n == p) return;
  if (p != task_dead) { p->lo = &here - RED_ZONE; GC_add_roots(p->lo, p->hi); }
  if (n->lo) { GC_remove_roots(n->lo, n->hi); n->lo = NULL; }
  sb.mem_base = n->hi;
  GC_set_stackbottom(NULL, &sb);
  task_cur = n;
  swapcontext(&p->ctx, &n->ctx);
  task_reap();
}

/* Текущая задача ждёт: выполнить следующую готовую; нет готовых -- взаимная блокировка. */
static void task_block(const char *mod, int line) {
  Task *n = ready_pop(), *t;
  task_cur->mod = mod; task_cur->line = line;
  if (n == NULL) {   /* место ожидания: первая ждущая в операции задача */
    for (t = task_all; t && !t->mod[0]; t = t->all) ;
    if (t) okc_trap(14, 0, t->mod, t->line);
    okc_trap(14, 0, mod, line);
  }
  task_switch(n);
}

static void task_wake(Task *t) { if (t) ready_push(t); }

static void task_start(void) {
  Task *t = task_cur;
  task_reap();
  t->fn(t->env);
  t->env = NULL;
  task_live--;
  if (task_live == 0 && main_joining) task_wake(task_main);
  for (Task **p = &task_all; *p; p = &(*p)->all)
    if (*p == t) { *p = t->all; break; }
  task_dead = t;
  task_block("", 0);
}

void okc_spawn(void (*fn)(void *), void *env) {
  Task *t = GC_malloc_uncollectable(sizeof(Task));
  if (t == NULL) okc_trap(7, 0, "", 0);
  memset(t, 0, sizeof(Task));
  t->stack = mmap(NULL, TASK_STACK, PROT_READ | PROT_WRITE,
    MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
  if (t->stack == MAP_FAILED) okc_trap(7, 0, "", 0);
  mprotect(t->stack, 4096, PROT_NONE);   /* переполнение стека -- отказ, а не порча */
  t->hi = t->stack + TASK_STACK;
  t->fn = fn; t->env = env;
  getcontext(&t->ctx);
  t->ctx.uc_stack.ss_sp = t->stack; t->ctx.uc_stack.ss_size = TASK_STACK;
  t->ctx.uc_link = NULL;
  makecontext(&t->ctx, task_start, 0);
  task_live++;
  t->mod = ""; t->all = task_all; task_all = t;
  ready_push(t);
}

static void tasks_init(void) {
  struct GC_stack_base sb;
  x_init();
  task_main = GC_malloc_uncollectable(sizeof(Task));
  memset(task_main, 0, sizeof(Task));
  GC_get_stack_base(&sb);
  task_main->hi = sb.mem_base;
  task_main->mod = ""; task_main->all = NULL; task_all = task_main;
  task_cur = task_main;
}

/* K-4: процесс заканчивается, когда закончились все задачи. */
static void tasks_join(void) {
  main_joining = 1;
  while (task_live > 0) task_block("", 0);
  if (getenv("OKC_XSTAT")) fprintf(stderr, "exchange heap: %ld objects\n", xs->live);
}

void *okc_channel(const Contract *c) {
  long n = (long) c->nstates * c->nmsgs;
  Chan *ch = (Chan *) (x_alloc(sizeof(Chan) + n * sizeof(int), XCHAN) + 1);
  ch->c = c; ch->nmsgs = c->nmsgs;
  memcpy(ch->next, c->next, n * sizeof(int));
  ch->end[0].ch = ch; ch->end[0].side = 0; ch->end[0].open = 1;
  ch->end[1].ch = ch; ch->end[1].side = 1; ch->end[1].open = 1;
  return &ch->end[0];
}

void *okc_peer(void *e) {
  End *x = e;
  return &x->ch->end[1 - x->side];
}

void okc_close(void *e) {
  End *x = e;
  Chan *ch;
  if (x == NULL) return;
  ch = x->ch;
  x->open = 0;
  task_wake(ch->end[1 - x->side].waiter);
  if (!ch->end[1 - x->side].open) {
    for (int d = 0; d < 2; d++)
      for (int k = 0; k < ch->count[d]; k++)
        okc_dispose(ch->q[d][(ch->head[d] + k) % QUEUE_CAP].p);
    x_release((XHead *) ch - 1);
  }
}

static void null_end(void *e, const char *mod, int line) { if (e == NULL) okc_trap(3, 0, mod, line); }

/* K-11: отправить сообщение номер idx; ждать, пока в очереди нет места. */
void okc_send(void *e, int idx, void *p, const char *mod, int line) {
  End *x = e;
  Chan *ch;
  int s, d;
  null_end(e, mod, line);
  ch = x->ch; s = x->side;
  d = ch->next[ch->state * ch->nmsgs + idx];
  if (d == 0) okc_trap(12, 0, mod, line);
  ch->state = d - 1;
  while (ch->count[s] == QUEUE_CAP && ch->end[1 - s].open) {
    x->waiter = task_cur; task_block(mod, line); x->waiter = NULL;
  }
  if (!ch->end[1 - s].open) { okc_dispose(p); return; }   /* получателя нет */
  ch->q[s][(ch->head[s] + ch->count[s]) % QUEUE_CAP].idx = idx;
  ch->q[s][(ch->head[s] + ch->count[s]) % QUEUE_CAP].p = p;
  ch->count[s]++;
  task_wake(ch->end[1 - s].waiter);
}

/* K-12: принять сообщение номер idx; NULL -- собеседник закрыл канал и очередь пуста. */
void *okc_receive(void *e, int idx, const char *mod, int line) {
  End *x = e;
  Chan *ch;
  int d;
  Msg *m;
  null_end(e, mod, line);
  ch = x->ch; d = 1 - x->side;
  while (ch->count[d] == 0) {
    if (!ch->end[d].open) return NULL;
    x->waiter = task_cur; task_block(mod, line); x->waiter = NULL;
  }
  m = &ch->q[d][ch->head[d]];
  if (m->idx != idx) okc_trap(13, 0, mod, line);
  ch->head[d] = (ch->head[d] + 1) % QUEUE_CAP; ch->count[d]--;
  task_wake(ch->end[d].waiter);   /* отправитель мог ждать места */
  return m->p;
}

/* K-13 */
int okc_closed(void *e, const char *mod, int line) {
  End *x = e;
  null_end(e, mod, line);
  return !x->ch->end[1 - x->side].open && x->ch->count[1 - x->side] == 0;
}

/* K-14: номер готовой альтернативы или -1, если ни одна уже не станет готова. Альтернатива
   k -- receive сообщения idx[k] из ends[k] (idx[k] >= 0) или closed(ends[k]). */
int okc_select(int n, void **ends, const int *idx, const char *mod, int line) {
  for (;;) {
    int alive = 0;
    for (int k = 0; k < n; k++) {
      End *x = ends[k];
      Chan *ch;
      int d;
      null_end(x, mod, line);
      ch = x->ch; d = 1 - x->side;
      if (idx[k] < 0) {
        if (!ch->end[d].open && ch->count[d] == 0) return k;
        alive = 1;
      } else if (ch->count[d] > 0) {
        int ok = 0;
        if (ch->q[d][ch->head[d]].idx == idx[k]) return k;
        for (int j = 0; j < n; j++)
          if (ends[j] == x && idx[j] == ch->q[d][ch->head[d]].idx) ok = 1;
        if (!ok) okc_trap(13, 0, mod, line);
        alive = 1;
      } else if (ch->end[d].open) alive = 1;
    }
    if (!alive) return -1;
    for (int k = 0; k < n; k++) ((End *) ends[k])->waiter = task_cur;
    task_block(mod, line);
    for (int k = 0; k < n; k++) ((End *) ends[k])->waiter = NULL;
  }
}

/* K-9, K-10: пространство имён процесса. Имя, которое обслуживает accept, хранит очередь
   серверных концов, ещё не принятых. */
typedef struct Name {
  struct Name *next;
  const Contract *c;
  Task *waiter;
  void *pending[QUEUE_CAP];
  int count;
  char text[XNAMELEN + 1];
} Name;

static Name *name_find(const char *s, long n, int make) {
  long k = olen(s, n);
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

void *okc_connect(const Contract *c, const char *s, long n, const char *mod, int line) {
  Name *x = name_find(s, n, 0);
  void *cl;
  if (x == NULL || x->c != c) return NULL;
  while (x->count == QUEUE_CAP) { ready_push(task_cur); task_block(mod, line); }
  cl = okc_channel(c);
  x->pending[x->count++] = okc_peer(cl);
  task_wake(x->waiter);
  return cl;
}

void *okc_accept(const Contract *c, const char *s, long n, const char *mod, int line) {
  Name *x = name_find(s, n, 1);
  void *sv;
  x->c = c;
  while (x->count == 0) { x->waiter = task_cur; task_block(mod, line); x->waiter = NULL; }
  sv = x->pending[0];
  memmove(x->pending, x->pending + 1, (x->count - 1) * sizeof(void *));
  x->count--;
  return sv;
}

