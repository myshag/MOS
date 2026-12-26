/* okcnet -- сетевые прокси пускача (PROCESSES.md, раздел 7.3; docs/IR.md, раздел 8).

   Прокси -- процесс системы, который пускач запускает сам (без образа):
     net:export:ПОРТ:/svc/Имя        -- раздаёт по TCP имя этой системы;
     net:import:ХОСТ:ПОРТ=/svc/Имя   -- обслуживает имя здесь, а разговоры ведёт с прокси
                                        export другой системы (другой обменной кучи).
   Прокси соединены одним TCP-соединением; по нему идут кадры { длина, разговор, вид, номер }
   с данными. Сообщение кодируется по раскладкам его блоков (N-4): граф объектов, указатели
   -- номера объектов; на другой стороне граф собирается в обменной куче заново. Концы
   каналов в сообщении через сеть не передаются: они закрываются, на той стороне -- NIL.
   Обрыв соединения закрывает все разговоры (N-6); закрытие канала сервером из-за
   нарушенного предусловия (V-6) передаётся с кодом и местом. Числа -- в порядке байтов
   машины (x86-64 с обеих сторон). Включается в okcsys.c после okcx.c. */

#include <errno.h>
#include <fcntl.h>
#include <netdb.h>
#include <poll.h>
#include <pthread.h>
#include <unistd.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <sys/socket.h>

enum { F_HELLO = 1, F_FP, F_OPEN, F_MSG, F_CLOSE };

typedef struct Frame { unsigned len, conv, kind; int idx; } Frame;   /* len -- данных */

typedef struct Conv {
  unsigned id;
  End *e;                      /* конец этого прокси; NULL -- разговор кончен */
  Msg *back;                   /* принятые из сети, но ещё не поставленные в очередь */
  int nback, capback, closing; /* closing: после очереди back закрыть конец */
  int fcode, fline;
  char fmod[32];
} Conv;

typedef struct Buf { char *p; long n, cap; } Buf;

static struct {
  int import, sock, pipe[2], eof;    /* eof: соединения больше нет */
  unsigned w0;                       /* счётчик пробуждений при запуске потока waker */
  Name *x;
  long fp;                           /* отпечаток имени, когда известен */
  Conv *cv;
  int ncv, cap;
  unsigned nextid;
  Buf in, out;
} N;

static void net_noop_task(void *t) { (void) t; }
static void net_noop(void) {}

static void buf_add(Buf *b, const void *p, long n) {
  if (b->n + n > b->cap) {
    while (b->n + n > b->cap) b->cap = b->cap ? 2 * b->cap : 4096;
    b->p = realloc(b->p, b->cap);
    if (b->p == NULL) okc_trap(7, 0, "", 0);
  }
  memcpy(b->p + b->n, p, n); b->n += n;
}

static void frame(unsigned conv, unsigned kind, int idx, const void *p, unsigned len) {
  Frame f = { len, conv, kind, idx };
  buf_add(&N.out, &f, sizeof f);
  if (len) buf_add(&N.out, p, len);
}

/* ---------- кодирование сообщения по раскладкам ---------- */

static void **enc_obj;
static long enc_n, enc_cap;

static long enc_index(void *p) {   /* номер объекта p (с 1), новый -- в конец списка */
  if (p == NULL) return 0;
  for (long k = 0; k < enc_n; k++) if (enc_obj[k] == p) return k + 1;
  if (enc_n == enc_cap) {
    enc_cap = enc_cap ? 2 * enc_cap : 64;
    enc_obj = realloc(enc_obj, enc_cap * sizeof(void *));
    if (enc_obj == NULL) okc_trap(7, 0, "", 0);
  }
  enc_obj[enc_n++] = p;
  return enc_n;
}

static long obj_len(XHead *h) {
  XLayout *l = xs->layouts[h->layout];
  return l->lead + (long) h->count * l->esize;
}

/* Закодировать сообщение p в b и освободить его (концы в нём закрываются). */
static void encode(void *p, Buf *b) {
  enc_n = 0;
  enc_index(p);
  for (long k = 0; k < enc_n; k++) {   /* список растёт, пока обходим */
    char *q = enc_obj[k], *el;
    XHead *h = (XHead *) q - 1;
    XLayout *l = xs->layouts[h->layout];
    int hdr[6] = { l->esize, l->lead, l->np, l->ne, (int) h->count, (int) obj_len(h) };
    long at;
    buf_add(b, hdr, sizeof hdr);
    buf_add(b, l->off, (l->np + l->ne) * sizeof(int));
    at = b->n;
    buf_add(b, q, obj_len(h));
    el = q + l->lead;
    for (unsigned i = 0; i < h->count; i++, el += l->esize) {
      for (int j = 0; j < l->np; j++) {
        long ix = enc_index(*(void **) (el + l->off[j]));
        memcpy(b->p + at + (el - q) + l->off[j], &ix, sizeof ix);
      }
      for (int j = 0; j < l->ne; j++) {
        void *z = NULL;
        memcpy(b->p + at + (el - q) + l->off[l->np + j], &z, sizeof z);
      }
    }
  }
  x_walk(p, 1, 0);
}

/* Собрать сообщение из данных d (n байт) в обменной куче; NULL -- данные испорчены. */
static void *decode(const char *d, long n) {
  long cnt = 0, at = 0;
  void **obj = NULL;
  void *r;
  while (at < n) {   /* объекты по порядку */
    int hdr[6], m, raw[5 + 256];
    XLayoutIR *ir = (XLayoutIR *) raw;
    XHead *h;
    if (at + (long) sizeof hdr > n) goto bad;
    memcpy(hdr, d + at, sizeof hdr); at += sizeof hdr;
    m = hdr[2] + hdr[3];
    if (hdr[0] < 0 || hdr[1] < 0 || hdr[2] < 0 || hdr[3] < 0 || hdr[4] < 0 || m > 256
        || (long) hdr[1] + (long) hdr[4] * hdr[0] != hdr[5] || at + m * 4L + hdr[5] > n)
      goto bad;
    ir->cache = 0; ir->esize = hdr[0]; ir->lead = hdr[1]; ir->np = hdr[2]; ir->ne = hdr[3];
    memcpy(ir->off, d + at, m * sizeof(int)); at += m * sizeof(int);
    for (int j = 0; j < m; j++)
      if (ir->off[j] < 0 || ir->off[j] + (long) sizeof(void *) > hdr[0]) goto bad;
    h = x_alloc(hdr[5], XOBJ);
    h->layout = x_intern(ir); h->count = hdr[4]; h->owner = TRANSIT;
    xs->live++;
    memcpy(h + 1, d + at, hdr[5]); at += hdr[5];
    obj = realloc(obj, (cnt + 1) * sizeof(void *));
    if (obj == NULL) okc_trap(7, 0, "", 0);
    obj[cnt++] = h + 1;
  }
  for (long k = 0; k < cnt; k++) {   /* номера -- снова указатели */
    char *q = obj[k], *el;
    XHead *h = (XHead *) q - 1;
    XLayout *l = xs->layouts[h->layout];
    el = q + l->lead;
    for (unsigned i = 0; i < h->count; i++, el += l->esize)
      for (int j = 0; j < l->np; j++) {
        long ix = *(long *) (el + l->off[j]);
        *(void **) (el + l->off[j]) = ix >= 1 && ix <= cnt ? obj[ix - 1] : NULL;
      }
  }
  r = cnt ? obj[0] : NULL;
  free(obj);
  return r;
bad:
  for (long k = 0; k < cnt; k++) {   /* указатели ещё номера: освобождать по одному */
    XHead *h = (XHead *) obj[k] - 1;
    x_release(h);
  }
  free(obj);
  return NULL;
}

/* ---------- разговоры ---------- */

static Conv *conv_add(unsigned id, End *e) {
  Conv *c;
  if (N.ncv == N.cap) {
    N.cap = N.cap ? 2 * N.cap : 16;
    N.cv = realloc(N.cv, N.cap * sizeof(Conv));
    if (N.cv == NULL) okc_trap(7, 0, "", 0);
  }
  c = &N.cv[N.ncv++];
  memset(c, 0, sizeof *c);
  c->id = id; c->e = e; e->owner = me;
  return c;
}

static Conv *conv_find(unsigned id) {
  for (int k = 0; k < N.ncv; k++) if (N.cv[k].id == id && N.cv[k].e) return &N.cv[k];
  return NULL;
}

/* Закончить разговор c: закрыть конец (после неотправленного -- освободить его). */
static void conv_end(Conv *c) {
  Chan *ch = c->e->ch;
  for (int k = 0; k < c->nback; k++) x_walk(c->back[k].p, 1, 0);
  free(c->back); c->back = NULL; c->nback = 0;
  if (c->fcode) {
    ch->fcode = c->fcode; ch->fline = c->fline; memcpy(ch->fmod, c->fmod, sizeof ch->fmod);
  }
  x_close(c->e); c->e = NULL;
}

/* Поставить принятые сообщения разговора c в очередь канала, пока есть место. */
static int conv_push(Conv *c) {
  End *x = c->e, *y = &x->ch->end[1 - x->side];
  Chan *ch = x->ch;
  int s = x->side, done = 0;
  while (c->nback > 0 && (ch->count[s] < QUEUE_CAP || !y->open)) {
    Msg m = c->back[0];
    int d = ch->next[ch->state * ch->nmsgs + m.idx];
    memmove(c->back, c->back + 1, --c->nback * sizeof(Msg));
    if (d > 0) ch->state = d - 1;
    if (!y->open) { x_walk(m.p, 1, 0); continue; }
    ch->q[s][(ch->head[s] + ch->count[s]) % QUEUE_CAP] = m;
    ch->count[s]++;
    x_wake(y->wproc, y->wtask);
    done = 1;
  }
  if (c->closing && c->nback == 0) { conv_end(c); done = 1; }
  return done;
}

/* Отправить в сеть сообщения, пришедшие на конец разговора c, и его закрытие. */
static int conv_pull(Conv *c) {
  End *x = c->e;
  Chan *ch = x->ch;
  int d = 1 - x->side, done = 0;
  while (ch->count[d] > 0) {
    Msg m = ch->q[d][ch->head[d]];
    Buf b = { 0 };
    ch->head[d] = (ch->head[d] + 1) % QUEUE_CAP; ch->count[d]--;
    x_wake(ch->end[d].wproc, ch->end[d].wtask);
    encode(m.p, &b);
    frame(c->id, F_MSG, m.idx, b.p, b.n);
    free(b.p);
    done = 1;
  }
  if (!ch->end[d].open && !c->closing) {
    struct { int code, line; char mod[32]; } f = { ch->fcode, ch->fline, { 0 } };
    memcpy(f.mod, ch->fmod, sizeof f.mod);
    frame(c->id, F_CLOSE, 0, &f, sizeof f);
    conv_end(c);
    done = 1;
  }
  return done;
}

/* ---------- кадры из сети ---------- */

static void on_open(unsigned id, const char *d, unsigned len) {
  struct { int nstates, nmsgs; long fp; } h;
  Contract c;
  Chan *ch;
  Conv *v;
  struct { int code, line; char mod[32]; } f = { 0, 0, { 0 } };
  if (len >= sizeof h) memcpy(&h, d, sizeof h);
  if (len < sizeof h || h.nstates <= 0 || h.nmsgs <= 0 || h.nstates > 4096 || h.nmsgs > 4096
      || (long) h.nstates * h.nmsgs * 4 + (long) sizeof h != len || N.x == NULL) {
    frame(id, F_CLOSE, 0, &f, sizeof f);   /* испорченный кадр: разговора не будет */
    return;
  }
  c.nstates = h.nstates; c.nmsgs = h.nmsgs; c.fp = h.fp; c.next = (const int *) (d + sizeof h);
  ch = x_channel(&c);
  v = conv_add(id, &ch->end[0]);
  if (N.x->server == 0 || N.x->fp != c.fp) {   /* сервера нет или контракт другой */
    x_close(&ch->end[1]); conv_end(v);
    frame(id, F_CLOSE, 0, &f, sizeof f);
    return;
  }
  ch->end[1].owner = TRANSIT;
  if (N.x->count < QUEUE_CAP) {   /* серверный конец -- в очередь имени, как у connect */
    N.x->pending[N.x->count++] = &ch->end[1];
    x_wake(N.x->wproc, N.x->wtask);
  } else {   /* очередь имени полна -- разговор не принят */
    x_close(&ch->end[1]); conv_end(v);
    frame(id, F_CLOSE, 0, &f, sizeof f);
  }
}

static void on_frame(Frame *f, const char *d) {
  Conv *c = conv_find(f->conv);
  if (f->kind == F_HELLO && !N.import) {
    N.x = x_name(d, f->len, 1);
  } else if (f->kind == F_FP && N.import) {
    if (f->len == sizeof N.fp) memcpy(&N.fp, d, sizeof N.fp);
    if (N.fp != 0) { N.x->fp = N.fp; x_name_room(N.x); }
  } else if (f->kind == F_OPEN && !N.import) {
    on_open(f->conv, d, f->len);
  } else if (f->kind == F_MSG && c) {
    void *p = f->idx >= 0 && f->idx < c->e->ch->nmsgs ? decode(d, f->len) : NULL;
    if (p == NULL) { c->closing = 1; return; }   /* испорченное сообщение -- конец разговора */
    if (c->nback == c->capback) {
      c->capback = c->capback ? 2 * c->capback : 4;
      c->back = realloc(c->back, c->capback * sizeof(Msg));
      if (c->back == NULL) okc_trap(7, 0, "", 0);
    }
    c->back[c->nback].idx = f->idx; c->back[c->nback].p = p; c->nback++;
  } else if (f->kind == F_CLOSE && c) {
    struct { int code, line; char mod[32]; } z;
    if (f->len == sizeof z) {
      memcpy(&z, d, sizeof z);
      c->fcode = z.code; c->fline = z.line; memcpy(c->fmod, z.mod, sizeof c->fmod);
    }
    c->closing = 1;
  }
}

/* Разобрать полные кадры из N.in. */
static void frames(void) {
  long at = 0;
  while (N.in.n - at >= (long) sizeof(Frame)) {
    Frame f;
    memcpy(&f, N.in.p + at, sizeof f);
    if (N.in.n - at - (long) sizeof f < (long) f.len) break;
    on_frame(&f, N.in.p + at + sizeof f);
    at += sizeof f + f.len;
  }
  memmove(N.in.p, N.in.p + at, N.in.n - at); N.in.n -= at;
}

/* ---------- цикл прокси ---------- */

/* Новые разговоры с именем (import): серверные концы из очереди имени. */
static int accept_local(void) {
  int done = 0;
  while (N.x->count > 0) {
    End *e = N.x->pending[0];
    Chan *ch = e->ch;
    struct { int nstates, nmsgs; long fp; } h = { ch->nstates, ch->nmsgs, ch->fp };
    Buf b = { 0 };
    long n = (long) ch->nstates * ch->nmsgs;
    memmove(N.x->pending, N.x->pending + 1, (N.x->count - 1) * sizeof(End *));
    N.x->count--;
    x_name_room(N.x);
    conv_add(++N.nextid, e);
    buf_add(&b, &h, sizeof h); buf_add(&b, ch->next, n * sizeof(int));
    frame(N.nextid, F_OPEN, 0, b.p, b.n);
    free(b.p);
    done = 1;
  }
  return done;
}

/* Один проход: всё, что можно сделать без ожидания. Блокировка взята. */
static int pump(void) {
  int done = 0;
  if (N.import && N.x->fp != 0) done |= accept_local();
  if (!N.import && !N.eof && N.fp == 0 && N.x && N.x->server != 0 && N.x->fp != 0) {
    N.fp = N.x->fp;
    frame(0, F_FP, 0, &N.fp, sizeof N.fp);
    done = 1;
  }
  for (int k = 0; k < N.ncv; k++) {
    Conv *c = &N.cv[k];
    if (c->e) done |= conv_push(c);
    if (c->e) done |= conv_pull(c);
  }
  for (int k = 0; k < N.ncv; k++)   /* убрать кончившиеся */
    if (N.cv[k].e == NULL) { N.cv[k] = N.cv[--N.ncv]; k--; }
  return done;
}

/* Подписаться на пробуждения: концы, имя. */
static void listen_all(void) {
  for (int k = 0; k < N.ncv; k++) { N.cv[k].e->wproc = me; N.cv[k].e->wtask = (void *) 1; }
  if (N.x) {
    if (N.import) { N.x->wproc = me; N.x->wtask = (void *) 1; }
    else N.x->cwait |= 1UL << (me - 1);
  }
}

/* Пробуждения процесса -- байт в канал pipe. Начальное значение счётчика берётся до
   первого прохода цикла (N.w0), чтобы не потерять пробуждение до запуска потока. */
static void *waker(void *arg) {
  unsigned *w = &xs->procs[me].wake, v = N.w0;
  (void) arg;
  for (;;) {
    futex(w, FUTEX_WAIT, v);
    unsigned n = __atomic_load_n(w, __ATOMIC_SEQ_CST);
    if (n != v) { v = n; if (write(N.pipe[1], "x", 1) < 0) {} }
  }
  return NULL;
}

/* Соединения больше нет (N-6): разговоры кончаются, когда принятое из сети поставлено в
   очереди; отправлять уже некуда. */
static void lost(void) {
  N.eof = 1; N.out.n = 0;
  for (int k = 0; k < N.ncv; k++) N.cv[k].closing = 1;
}

static int sock_io(short re) {   /* 0 -- соединение кончилось */
  char tmp[65536];
  long r;
  if (re & POLLIN) {
    r = read(N.sock, tmp, sizeof tmp);
    if (r == 0 || (r < 0 && errno != EAGAIN && errno != EINTR)) return 0;
    if (r > 0) buf_add(&N.in, tmp, r);
  }
  if (re & (POLLERR | POLLHUP) && !(re & POLLIN)) return 0;
  return 1;
}

static void flush_out(void) {
  while (N.out.n > 0) {
    long r = write(N.sock, N.out.p, N.out.n);
    if (r <= 0) return;
    memmove(N.out.p, N.out.p + r, N.out.n - r); N.out.n -= r;
  }
}

static void net_loop(void) {
  XProc *p = &xs->procs[me];
  for (;;) {
    struct pollfd pf[2];
    int idle;
    x_lock();
    while (pump()) ;
    if (N.eof) N.out.n = 0; else flush_out();
    /* import простаивает, когда разговоров нет и ответ той системы уже получен; export --
       никогда: он ждёт сети, пока прокси import не уйдёт */
    idle = N.import && N.fp != 0 && N.ncv == 0 && N.out.n == 0 && !N.eof;
    if (p->stop || (N.eof && N.ncv == 0)) { x_unlock(); break; }
    listen_all();
    p->seen = p->wake;
    p->idle = idle; p->sleeping = idle;
    if (idle) x_event();
    x_unlock();
    pf[0].fd = N.eof ? -1 : N.sock; pf[0].events = POLLIN | (N.out.n ? POLLOUT : 0);
    pf[0].revents = 0;
    pf[1].fd = N.pipe[0]; pf[1].events = POLLIN; pf[1].revents = 0;
    poll(pf, 2, -1);
    x_lock();
    p->sleeping = 0; p->idle = 0;
    if (pf[1].revents & POLLIN) { char t[64]; if (read(N.pipe[0], t, sizeof t) < 0) {} }
    if (pf[0].revents && !sock_io(pf[0].revents)) lost();   /* имя снимет пускач (K-4) */
    frames();
    x_unlock();
  }
  close(N.sock);
}

static int net_connect(const char *host, const char *port) {
  struct addrinfo hints, *ai;
  int s = -1;
  memset(&hints, 0, sizeof hints);
  hints.ai_family = AF_INET; hints.ai_socktype = SOCK_STREAM;
  if (getaddrinfo(host, port, &hints, &ai) != 0) return -1;
  for (int t = 0; t < 20 && s < 0; t++) {   /* та система могла ещё не начать слушать */
    s = socket(ai->ai_family, SOCK_STREAM, 0);
    if (s >= 0 && connect(s, ai->ai_addr, ai->ai_addrlen) != 0) {
      close(s); s = -1; usleep(100000);
    }
  }
  freeaddrinfo(ai);
  return s;
}

static int net_listen(const char *port) {
  struct sockaddr_in a;
  int s = socket(AF_INET, SOCK_STREAM, 0), one = 1, c;
  if (s < 0) return -1;
  setsockopt(s, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
  memset(&a, 0, sizeof a);
  a.sin_family = AF_INET; a.sin_port = htons(atoi(port)); a.sin_addr.s_addr = htonl(INADDR_ANY);
  if (bind(s, (struct sockaddr *) &a, sizeof a) != 0 || listen(s, 1) != 0) { close(s); return -1; }
  c = accept(s, NULL, NULL);
  close(s);
  return c;
}

/* Процесс прокси k по описанию arg ("net:..."); не возвращается. */
static void net_main(int k, const char *arg) {
  char *spec = strdup(arg + 4);
  pthread_t t;
  int one = 1;
  me = k;
  x_local_wake = net_noop_task; x_local_all = net_noop;
  memset(&N, 0, sizeof N);
  if (strncmp(spec, "import:", 7) == 0) {
    char *host = spec + 7, *port = strchr(host, ':'), *name = strchr(spec, '=');
    if (!port || !name) _exit(2);
    *port++ = 0; *name++ = 0;
    N.import = 1;
    x_lock(); N.x = x_name(name, strlen(name), 1); x_unlock();
    N.sock = net_connect(host, port);
    if (N.sock < 0) _exit(0);   /* той системы нет: пускач снимет имя -- errUnavailable */
    frame(0, F_HELLO, 0, name, strlen(name));
  } else if (strncmp(spec, "export:", 7) == 0) {
    char *port = spec + 7, *name = strchr(port, ':');
    if (!name) _exit(2);
    *name++ = 0;
    N.sock = net_listen(port);
    if (N.sock < 0) { fprintf(stderr, "okcsys: cannot listen on %s\n", port); _exit(2); }
  } else _exit(2);
  setsockopt(N.sock, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
  fcntl(N.sock, F_SETFL, O_NONBLOCK);
  if (pipe(N.pipe) != 0) _exit(2);
  fcntl(N.pipe[0], F_SETFL, O_NONBLOCK);
  N.w0 = __atomic_load_n(&xs->procs[me].wake, __ATOMIC_SEQ_CST);
  pthread_create(&t, NULL, waker, NULL);
  net_loop();
  _exit(0);
}
