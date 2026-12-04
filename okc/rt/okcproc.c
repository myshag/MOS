/* ---------- процессы, задачи и каналы (PROCESSES.md, разделы 2 и 4) ----------
   Процесс Оберона-К на Linux -- процесс ОС. Обменная куча, каналы и имена -- в okcx.c: в
   общей памяти, если процесс запущен пускачом okcsys (переменные окружения OKC_XFD -- файл
   общей области, OKC_PROC -- номер процесса), иначе в частной области.

   Задача -- контекст ucontext со своим стеком (mmap). Задачи переключаются только в
   блокирующих операциях (K-2). Сборщик мусора просматривает стек текущей задачи (дно
   сообщается GC_set_stackbottom), а стеки остальных задач -- как корни: при уходе с задачи
   её занятая часть стека регистрируется GC_add_roots, при возвращении снимается.
   Структуры задач -- в несобираемой памяти сборщика: так видны сохранённые регистры.

   Операции каналов выполняются под блокировкой области; задача ждёт, держа её, а процесс
   отпускает её, только когда засыпает (proc_sleep): ни одна его задача не готова, но
   разбудить их может другой процесс (у ждущей задачи remote). Если и этого нет --
   взаимная блокировка (K-19). Взаимную блокировку нескольких процессов (все спят) находит
   пускач: он будит один процесс с отметкой deadlock, и тот кончается ловушкой. */

#include "okcx.c"

#define TASK_STACK (8L << 20)
#define RED_ZONE 256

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
  int ready, blocked, remote; /* remote -- разбудить её может другой процесс */
} Task;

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

static void wake_task(void *t) { ready_push(t); }

static void wake_all(void) {
  for (Task *t = task_all; t; t = t->all) if (t->blocked) ready_push(t);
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

static void deadlock(const char *mod, int line) {
  Task *t;
  for (t = task_all; t && !t->mod[0]; t = t->all) ;   /* первая ждущая в операции задача */
  if (t) okc_trap(14, 0, t->mod, t->line);
  okc_trap(14, 0, mod, line);
}

/* Процесс засыпает (блокировка отпущена), пока его не разбудят. seen -- последнее
   полученное пробуждение: если другой процесс разбудил этот, пока тот ещё работал
   (wake # seen), он не засыпает -- иначе пробуждение терялось бы, и пускач принимал бы
   ждущий процесс за взаимную блокировку. */
static void proc_sleep(void) {
  XProc *p = &xs->procs[me];
  fflush(stdout);
  if (p->wake == p->seen) {
    p->sleeping = 1;
    x_event();
    x_unlock();
    while (__atomic_load_n(&p->wake, __ATOMIC_SEQ_CST) == p->seen && !p->deadlock && !p->stop)
      futex(&p->wake, FUTEX_WAIT, p->seen);
    x_lock();
    p->sleeping = 0;
  }
  p->seen = p->wake;
}

/* Текущая задача ждёт: выполнить следующую готовую. */
static void task_block(const char *mod, int line, int remote) {
  Task *n, *t;
  int any;
  task_cur->mod = mod; task_cur->line = line;
  task_cur->remote = remote; task_cur->blocked = task_cur != task_dead;
  while ((n = ready_pop()) == NULL) {
    any = 0;
    for (t = task_all; t; t = t->all) if (t->blocked && t->remote) any = 1;
    if (!any) deadlock(mod, line);
    proc_sleep();
    if (xs->procs[me].deadlock) deadlock(mod, line);
    wake_all();
  }
  task_switch(n);
  task_cur->blocked = 0;
}

static void task_start(void) {
  Task *t = task_cur;
  task_reap();
  t->blocked = 0;
  x_unlock();
  t->fn(t->env);
  x_lock();
  t->env = NULL;
  task_live--;
  if (task_live == 0 && main_joining) ready_push(task_main);
  for (Task **p = &task_all; *p; p = &(*p)->all)
    if (*p == t) { *p = t->all; break; }
  task_dead = t;
  task_block("", 0, 0);
}

/* okc_spawn слабая: программа может дать свою (задачи ядра kernel/KTask.m, xtest/gc). */
__attribute__((weak)) void okc_spawn(void (*fn)(void *), void *env) {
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

/* Область обменной кучи: общая (от пускача) или своя. */
static void procs_init(void) {
  const char *fd = getenv("OKC_XFD"), *k = getenv("OKC_PROC");
  char *b;
  if (fd && k) {
    b = mmap(XBASE, XREGION, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_FIXED_NOREPLACE,
      atoi(fd), 0);
    if (b != XBASE) { fprintf(stderr, "okc: cannot map the exchange heap\n"); exit(2); }
    xs = (XSys *) b; me = atoi(k);
    if (me < 1 || me > xs->nprocs) { fprintf(stderr, "okc: bad process number\n"); exit(2); }
  } else {
    b = mmap(NULL, XREGION, PROT_READ | PROT_WRITE,
      MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    if (b == MAP_FAILED) okc_trap(7, 0, "", 0);
    x_setup(b, 0);
    me = 1; xs->nprocs = 1; xs->procs[1].pid = getpid(); xs->procs[1].live = 1;
  }
  x_local_wake = wake_task; x_local_all = wake_all;
}

static void tasks_init(void) {
  struct GC_stack_base sb;
  procs_init();
  task_main = GC_malloc_uncollectable(sizeof(Task));
  memset(task_main, 0, sizeof(Task));
  GC_get_stack_base(&sb);
  task_main->hi = sb.mem_base;
  task_main->mod = ""; task_main->all = NULL; task_all = task_main;
  task_cur = task_main;
}

/* K-4: процесс заканчивается, когда закончились все задачи. */
static void tasks_join(void) {
  x_lock();
  main_joining = 1;
  while (task_live > 0) task_block("", 0, 0);
  if (!xs->multi && getenv("OKC_XSTAT"))
    fprintf(stderr, "exchange heap: %ld objects\n", xs->live);
  x_unlock();
}

/* ---------- операции, которые вызывает код программы ---------- */

/* В нескольких процессах вывод до операции канала виден раньше того, что она вызовет. */
static void x_flush(void) { if (xs->multi) fflush(stdout); }

static void null_end(void *e, const char *mod, int line) {
  if (e == NULL) { x_unlock(); okc_trap(3, 0, mod, line); }
}

static void trap_unlocked(int kind, const char *mod, int line) {
  x_unlock(); okc_trap(kind, 0, mod, line);
}

/* Разбудить задачу, ждущую на конце y. */
static void wake_end(End *y) { x_wake(y->wproc, y->wtask); }

/* Задача ждёт на конце x; разбудить её может другой процесс, если собеседник не у нас. */
static void wait_end(End *x, const char *mod, int line) {
  End *y = &x->ch->end[1 - x->side];
  x->wproc = me; x->wtask = task_cur;
  task_block(mod, line, xs->multi && y->owner != me);
  x->wtask = NULL;
}

/* Новый обнулённый объект обменной кучи из size байт с раскладкой d. okc_xnew и okc_dispose
   слабые: программа без каналов может дать свои (обменная куча ядра kernel/KXHeap.m). */
__attribute__((weak)) void *okc_xnew(long size, XLayoutIR *d) {
  XHead *h;
  x_lock();
  if (d->cache == 0) d->cache = x_intern(d) + 1;
  h = x_alloc(size, XOBJ);
  h->layout = d->cache - 1;
  h->count = d->esize > 0 && size > d->lead ? (size - d->lead) / d->esize : 0;
  xs->live++;
  x_unlock();
  return h + 1;
}

/* Освободить объект p со всем, чем он владеет; концы каналов в нём закрыть. */
__attribute__((weak)) void okc_dispose(void *p) {
  if (p == NULL) return;
  x_lock(); x_flush(); x_walk(p, 1, 0); x_unlock();
}

/* Операции каналов слабые, как okc_spawn: программа может дать свои (каналы ядра
   kernel/KChan.m на Linux, xtest.sh). */
__attribute__((weak)) void *okc_channel(const Contract *c) {
  Chan *ch;
  x_lock(); ch = x_channel(c); x_unlock();
  return &ch->end[0];
}

__attribute__((weak)) void *okc_peer(void *e) {
  End *x = e;
  return &x->ch->end[1 - x->side];
}

__attribute__((weak)) void okc_close(void *e) {
  if (e == NULL) return;
  x_lock(); x_flush(); x_close(e); x_unlock();
}

/* K-11: отправить сообщение номер idx; ждать, пока в очереди нет места. */
__attribute__((weak)) void okc_send(void *e, int idx, void *p, const char *mod, int line) {
  End *x = e, *y;
  Chan *ch;
  int s, d;
  x_lock();
  null_end(e, mod, line);
  x_flush();
  ch = x->ch; s = x->side; y = &ch->end[1 - s];
  d = ch->next[ch->state * ch->nmsgs + idx];
  if (p == NULL) trap_unlocked(3, mod, line);
  if (d == 0) trap_unlocked(12, mod, line);
  ch->state = d - 1;
  while (ch->count[s] == QUEUE_CAP && y->open) wait_end(x, mod, line);
  if (!y->open) x_walk(p, 1, 0);   /* получателя нет */
  else {
    x_walk(p, 0, TRANSIT);
    ch->q[s][(ch->head[s] + ch->count[s]) % QUEUE_CAP].idx = idx;
    ch->q[s][(ch->head[s] + ch->count[s]) % QUEUE_CAP].p = p;
    ch->count[s]++;
    wake_end(y);
  }
  x_unlock();
}

/* K-12: принять сообщение номер idx; NULL -- собеседник закрыл канал и очередь пуста. */
__attribute__((weak)) void *okc_receive(void *e, int idx, const char *mod, int line) {
  End *x = e;
  Chan *ch;
  int d;
  Msg *m;
  void *p = NULL;
  x_lock();
  null_end(e, mod, line);
  ch = x->ch; d = 1 - x->side;
  while (ch->count[d] == 0 && ch->end[d].open) wait_end(x, mod, line);
  if (ch->count[d] > 0) {
    m = &ch->q[d][ch->head[d]];
    if (m->idx != idx) trap_unlocked(13, mod, line);
    p = m->p;
    ch->head[d] = (ch->head[d] + 1) % QUEUE_CAP; ch->count[d]--;
    x_walk(p, 0, me);
    wake_end(&ch->end[d]);   /* отправитель мог ждать места */
  }
  x_unlock();
  return p;
}

/* K-13 */
__attribute__((weak)) int okc_closed(void *e, const char *mod, int line) {
  End *x = e;
  int r;
  x_lock();
  null_end(e, mod, line);
  r = !x->ch->end[1 - x->side].open && x->ch->count[1 - x->side] == 0;
  x_unlock();
  return r;
}

/* Состояние альтернативы k select: 1 -- готова, 0 -- может стать готовой, -1 -- никогда. */
static int alt_state(int n, void **ends, const int *idx, int k, const char *mod, int line) {
  End *x = ends[k];
  Chan *ch;
  int d, ok = 0;
  null_end(x, mod, line);
  ch = x->ch; d = 1 - x->side;
  if (idx[k] < 0) return !ch->end[d].open && ch->count[d] == 0 ? 1 : 0;
  if (ch->count[d] > 0) {
    if (ch->q[d][ch->head[d]].idx == idx[k]) return 1;
    for (int j = 0; j < n; j++)
      if (ends[j] == x && idx[j] == ch->q[d][ch->head[d]].idx) ok = 1;
    if (!ok) trap_unlocked(13, mod, line);
    return 0;
  }
  return ch->end[d].open ? 0 : -1;
}

/* K-14: номер готовой альтернативы или -1, если ни одна уже не станет готова. Альтернатива
   k -- receive сообщения idx[k] из ends[k] (idx[k] >= 0) или closed(ends[k]). */
__attribute__((weak)) int okc_select(int n, void **ends, const int *idx, const char *mod, int line) {
  int r = -1, remote;
  x_lock();
  for (;;) {
    int alive = 0, st;
    for (int k = 0; k < n; k++) {
      st = alt_state(n, ends, idx, k, mod, line);
      if (st == 1) { r = k; break; }
      if (st == 0) alive = 1;
    }
    if (r >= 0 || !alive) break;
    remote = 0;
    for (int k = 0; k < n; k++) {
      End *x = ends[k];
      x->wproc = me; x->wtask = task_cur;
      if (xs->multi && x->ch->end[1 - x->side].owner != me) remote = 1;
    }
    task_block(mod, line, remote);
    for (int k = 0; k < n; k++) ((End *) ends[k])->wtask = NULL;
  }
  x_unlock();
  return r;
}

/* K-9: соединиться с сервером имени s; NULL -- имя никто не обслуживает или контракт другой. */
__attribute__((weak)) void *okc_connect(const Contract *c, const char *s, long n, const char *mod, int line) {
  Name *x;
  Chan *ch = NULL;
  x_lock();
  x_flush();
  x = x_name(s, olen(s, n), 0);
  /* Пока сервер не принял имя впервые, контракт имени неизвестен -- ждать. */
  while (x != NULL && x->server != 0
      && (x->fp == 0 || (x->fp == c->fp && x->count == QUEUE_CAP))) {
    x->cwait |= 1UL << (me - 1);
    task_block(mod, line, xs->multi && x->server != me);
  }
  if (x != NULL && x->server != 0 && x->fp == c->fp) {
    ch = x_channel(c);
    ch->end[1].owner = TRANSIT;
    x->pending[x->count++] = &ch->end[1];
    x_wake(x->wproc, x->wtask);
  }
  x_unlock();
  return ch ? &ch->end[0] : NULL;
}

/* K-10: ждать следующего клиента имени s; NULL -- имя обслуживает другой процесс или
   контракт другой. */
__attribute__((weak)) void *okc_accept(const Contract *c, const char *s, long n, const char *mod, int line) {
  Name *x;
  End *sv = NULL;
  x_lock();
  x = x_name(s, olen(s, n), 1);
  if (x->server == 0) x->server = me;
  if (x->server == me && x->fp == 0) { x->fp = c->fp; x_name_room(x); }
  if (x->server == me && x->fp == c->fp) {
    while (x->count == 0) {
      x->wproc = me; x->wtask = task_cur;
      task_block(mod, line, xs->multi);
      x->wtask = NULL;
    }
    sv = x->pending[0];
    memmove(x->pending, x->pending + 1, (x->count - 1) * sizeof(End *));
    x->count--;
    sv->owner = me;
    x_name_room(x);
  }
  x_unlock();
  return sv;
}

/* ---------- сервисы (PROCESSES.md, раздел 6) ----------
   Описатель сервиса строит okc (docs/IR.md, раздел 3): контракт (запрос i -- сообщение i,
   ответ -- nprocs + i), имя /svc/Имя, функция выполнения запроса (у сервера) и кэш
   соединения (у клиента). Запрос и ответ -- один и тот же блок обменной кучи с параметрами
   процедуры: сервер выполняет процедуру прямо над ним и посылает его обратно. */

int okc_svc_entry;             /* 15: процедуру сервиса вызывает сервер по запросу (V-6) */
static jmp_buf *svc_jump;      /* куда вернуться при нарушении предусловия запроса */
static int svc_code, svc_line;
static const char *svc_mod;

/* okc_trap: нарушено предусловие процедуры сервиса, вызванной по запросу клиента. */
static void svc_fault(int code, const char *mod, int line) {
  if (svc_jump) { svc_code = code; svc_mod = mod; svc_line = line; longjmp(*svc_jump, 1); }
}

typedef struct Service {
  Contract c;
  const char *path;
  int nprocs;
  void (*dispatch)(int, void *);
  void *conn;                  /* у клиента: конец канала к сервису или NULL */
  void *(*state)(void *, int); /* у сервера: копия переменных программы (V-11) */
  const long *statefp;         /* отпечаток их типов; 0 -- сохранять нельзя */
} Service;

/* Файл состояния сервиса (V-11): $OKC_STATE_DIR/Имя.state; 0 -- состояние не хранится. */
static int svc_state_path(Service *sv, char *buf, size_t n) {
  const char *dir = getenv("OKC_STATE_DIR"), *b = strrchr(sv->path, '/');
  if (dir == NULL || sv->state == NULL || *sv->statefp == 0) return 0;
  snprintf(buf, n, "%s/%s.state", dir, b ? b + 1 : sv->path);
  return 1;
}

/* Restore: переменные программы из файла, если он записан программой того же отпечатка. */
static void svc_restore(Service *sv) {
  char path[512];
  long hdr[2], sz;
  FILE *f;
  if (!svc_state_path(sv, path, sizeof path) || (f = fopen(path, "rb")) == NULL) return;
  sz = (char *) sv->state(NULL, 2) - (char *) NULL;
  if (fread(hdr, sizeof hdr, 1, f) == 1 && hdr[0] == *sv->statefp && hdr[1] == sz) {
    char *buf = malloc(sz ? sz : 1);
    if (buf && fread(buf, 1, sz, f) == (size_t) sz) sv->state(buf, 0);
    free(buf);
  }
  fclose(f);
}

/* Snapshot: переменные программы в файл (через временный, чтобы не оставить половину). */
static void svc_snapshot(Service *sv) {
  char path[512], tmp[520];
  long hdr[2];
  char *buf;
  FILE *f;
  if (!svc_state_path(sv, path, sizeof path)) return;
  hdr[0] = *sv->statefp; hdr[1] = (char *) sv->state(NULL, 2) - (char *) NULL;
  buf = malloc(hdr[1] ? hdr[1] : 1);
  if (buf == NULL) return;
  sv->state(buf, 1);
  snprintf(tmp, sizeof tmp, "%s.tmp", path);
  f = fopen(tmp, "wb");
  if (f != NULL) {
    int ok = fwrite(hdr, sizeof hdr, 1, f) == 1 && fwrite(buf, 1, hdr[1], f) == (size_t) hdr[1];
    if (fclose(f) == 0 && ok) rename(tmp, path); else remove(tmp);
  }
  free(buf);
}

/* Заглушка клиента: послать запрос i (блок m) и вернуть ответ; NULL -- сервис недоступен
   (V-7), блок m тогда освобождён. */
__attribute__((weak)) void *okc_svc_call(Service *sv, int i, void *m, const char *mod, int line) {
  void *r;
  if (sv->conn == NULL) sv->conn = okc_connect(&sv->c, sv->path, XNAMELEN, mod, line);
  if (sv->conn == NULL) { okc_dispose(m); return NULL; }
  okc_send(sv->conn, i, m, mod, line);
  r = okc_receive(sv->conn, sv->nprocs + i, mod, line);
  if (r == NULL) {   /* V-6: сервер мог закрыть канал из-за нарушенного предусловия */
    static char fmod[32];
    Chan *ch = ((End *) sv->conn)->ch;
    int code, fline;
    x_lock();
    code = ch->fcode; fline = ch->fline; memcpy(fmod, ch->fmod, sizeof fmod);
    x_unlock();
    okc_close(sv->conn); sv->conn = NULL;
    if (code != 0) okc_trap(1, code, fmod, fline);
  }
  return r;
}

/* D-5: то, что сервер передаёт наследнику, -- концы разговоров и копия состояния. */
typedef struct Hand { long fp, size; int ncl; End *cl[]; } Hand;

/* Отдать имя x наследнику в точке покоя: все разговоры между запросами (V-8), запросы в
   очередях каналов уходят вместе с каналами. Блокировка взята. */
static void svc_handoff(Service *sv, Name *x, End **cl, int ncl) {
  long fp = 0, sz = 0;
  Hand *h;
  if (sv->state != NULL && *sv->statefp != 0) {
    fp = *sv->statefp; sz = (char *) sv->state(NULL, 2) - (char *) NULL;
  }
  h = (Hand *) (x_alloc(sizeof(Hand) + ncl * sizeof(End *) + sz, XMETA) + 1);
  h->fp = fp; h->size = sz; h->ncl = ncl;
  for (int k = 0; k < ncl; k++) { h->cl[k] = cl[k]; cl[k]->owner = x->heir; cl[k]->wtask = NULL; }
  if (sz > 0) sv->state(h->cl + ncl, 1);
  x->hand = h; x->server = x->heir; x->heir = 0;
  if (x->wproc == me) x->wtask = NULL;
  x_wake_proc(x->server);
}

/* Наследник: ждать, пока сервер отдаст имя x (или кончится), и принять разговоры и
   состояние. Результат -- число принятых концов в *cl. Блокировка взята. */
static int svc_inherit(Service *sv, Name *x, End ***cl, int *cap) {
  Hand *h;
  int n = 0;
  xs->procs[me].idle = 1;
  while (x->server != me && x->server != 0) task_block("", 0, 1);   /* будит svc_handoff */
  xs->procs[me].idle = 0;
  if (x->server == 0) { x->server = me; x->heir = 0; }
  h = x->hand; x->hand = NULL;
  if (h == NULL) return 0;
  *cap = h->ncl > 16 ? h->ncl : 16;
  *cl = malloc(*cap * sizeof(End *));
  if (*cl == NULL) { x_unlock(); okc_trap(7, 0, "", 0); }
  for (n = 0; n < h->ncl; n++) (*cl)[n] = h->cl[n];
  if (h->fp != 0 && sv->state != NULL && h->fp == *sv->statefp
      && h->size == (char *) sv->state(NULL, 2) - (char *) NULL)
    sv->state(h->cl + h->ncl, 0);
  x_release((XHead *) h - 1);
  return n;
}

/* Сервер: принимать разговоры по имени сервиса и выполнять запросы строго по одному (V-8),
   по кругу между клиентами. Кончается, когда пускач велит (все процессы ждут), а без
   пускача -- когда клиентов больше не будет. */
__attribute__((weak)) void okc_svc_serve(Service *sv) {
  End **cl = NULL;
  int ncl = 0, cap = 0, next = 0;
  Name *x;
  int owner, heir = 0;
  long done = 0;               /* выполненные запросы */
  x_lock();
  x = x_name(sv->path, strlen(sv->path), 1);
  if (x->heir == me || (x->server == me && x->hand != NULL)) {
    heir = 1; ncl = svc_inherit(sv, x, &cl, &cap);
  }
  if (x->server == 0) x->server = me;
  if (x->server == me && x->fp == 0) { x->fp = sv->c.fp; x_name_room(x); }
  owner = x->server == me && x->fp == sv->c.fp;
  if (owner && !heir) { x_unlock(); svc_restore(sv); x_lock(); }
  while (x->server == me && x->fp == sv->c.fp && !xs->procs[me].stop) {
    int found = -1;
    if (x->heir != 0 && done > 0) { svc_handoff(sv, x, cl, ncl); ncl = 0; owner = 0; break; }
    while (x->count > 0) {                       /* новые клиенты */
      if (ncl == cap) {
        cap = cap ? 2 * cap : 16;
        cl = realloc(cl, cap * sizeof(End *));
        if (cl == NULL) { x_unlock(); okc_trap(7, 0, "", 0); }
      }
      cl[ncl] = x->pending[0]; cl[ncl]->owner = me; ncl++;
      memmove(x->pending, x->pending + 1, (x->count - 1) * sizeof(End *));
      x->count--;
      x_name_room(x);
    }
    for (int k = 0; k < ncl; k++) {              /* ушедшие клиенты */
      Chan *ch = cl[k]->ch;
      int d = 1 - cl[k]->side;
      if (ch->count[d] == 0 && !ch->end[d].open) {
        x_close(cl[k]); cl[k] = cl[--ncl]; k--;
      }
    }
    for (int k = 0; k < ncl && found < 0; k++) {
      int j = (next + k) % ncl;
      if (cl[j]->ch->count[1 - cl[j]->side] > 0) found = j;
    }
    if (found >= 0) {
      End *e = cl[found];
      Chan *ch = e->ch;
      int d = 1 - e->side, i = ch->q[d][ch->head[d]].idx;
      void *p = ch->q[d][ch->head[d]].p;
      ch->head[d] = (ch->head[d] + 1) % QUEUE_CAP; ch->count[d]--;
      x_walk(p, 0, me);
      wake_end(&ch->end[d]);
      next = found + 1; done++;
      x_unlock();
      jmp_buf jb;
      if (setjmp(jb) == 0) {
        svc_jump = &jb;
        sv->dispatch(i, p);
        svc_jump = NULL;
        okc_send(e, sv->nprocs + i, p, "", 0);
        x_lock();
      } else {   /* V-6: клиент нарушил предусловие -- закрыть разговор, ловушка у клиента */
        svc_jump = NULL;
        x_lock();
        ch->fcode = svc_code; ch->fline = svc_line;
        strncpy(ch->fmod, svc_mod, sizeof ch->fmod - 1);
        x_walk(p, 1, 0);
        x_close(e);
        for (int k = 0; k < ncl; k++) if (cl[k] == e) { cl[k] = cl[--ncl]; break; }
      }
      continue;
    }
    if (!xs->multi && task_live == 0 && ncl == 0) break;   /* клиентов не будет */
    x->wproc = me; x->wtask = task_cur;
    for (int k = 0; k < ncl; k++) { cl[k]->wproc = me; cl[k]->wtask = task_cur; }
    xs->procs[me].idle = 1;
    task_block("", 0, xs->multi);
    xs->procs[me].idle = 0;
    x->wtask = NULL;
    for (int k = 0; k < ncl; k++) cl[k]->wtask = NULL;
  }
  if (owner && x->heir != 0 && x->server == me) {   /* конец -- отдать имя наследнику */
    svc_handoff(sv, x, cl, ncl); ncl = 0; owner = 0;
  }
  for (int k = 0; k < ncl; k++) x_close(cl[k]);
  free(cl);
  x_unlock();
  if (owner) svc_snapshot(sv);
}
