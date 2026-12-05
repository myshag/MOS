/* okcsys -- пускач процессов Оберона-К на Linux (PROCESSES.md, раздел 2; docs/IR.md, раздел 8).

   okcsys [-plan файл шаблон] образ[=имя,+имя...] ...

   Создаёт общую область обменной кучи (memfd) и отображает её по адресу XBASE, привязывает
   перечисленные имена к процессам (N-1: привязки задаёт окружение, а не программа) и
   запускает каждый образ отдельным процессом ОС (OKC_XFD -- файл области, OKC_PROC -- номер
   процесса). Затем ждёт: когда процесс кончается (выход, halt или ловушка), освобождает его
   объекты обменной кучи, закрывает его концы каналов и снимает его имена (K-4) -- собеседники
   видят закрытый канал. Если все живые процессы спят, это взаимная блокировка (K-19): пускач
   будит первый из них с отметкой deadlock, и тот кончается ловушкой; если ждут только
   сервисы (запросов больше не будет), он велит им закончиться. Код возврата -- код
   первого процесса, кончившегося неудачно, иначе 0. Образ с +имя -- новая версия сервера
   имени: она забирает имя у работающей в точке покоя, с состоянием и разговорами (D-5).
   С -plan процессы берутся и из плана (строки Deploy.Print; образ -- шаблон, в котором %n
   -- имя образа, %v -- версия), и упавший сервис плана пускач запускает заново (D-2). */

#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <signal.h>
#include <sys/mman.h>
#include <sys/wait.h>

void okc_trap(int kind, int code, const char *mod, int line) __attribute__((noreturn));
void okc_trap(int kind, int code, const char *mod, int line) {
  (void) code; (void) mod; (void) line;
  fprintf(stderr, "okcsys: %s\n", kind == 7 ? "out of memory" : "internal error");
  exit(2);
}

#include "okcx.c"
#include "okcnet.c"

static void on_child(int sig) { (void) sig; x_event(); }

/* Привязать имена списка s (через запятую) к процессу k; +имя -- k станет наследником
   сервера имени (D-5): заберёт имя вместе с его состоянием и разговорами. */
static void bind_names(char *s, int k) {
  char *t;
  for (t = strtok(s, ","); t; t = strtok(NULL, ","))
    if (t[0] == '+') x_name(t + 1, strlen(t + 1), 1)->heir = k;
    else x_name(t, strlen(t), 1)->server = k;
}

/* Все живые процессы спят и никто их не будил. */
static int all_asleep(void) {
  int any = 0;
  for (int k = 1; k <= xs->nprocs; k++) {
    XProc *p = &xs->procs[k];
    if (!p->live) continue;
    if (!p->sleeping || p->wake != p->seen) return 0;
    any = 1;
  }
  return any;
}

/* Процессы системы: образ (или описание прокси net:...), перезапускать ли при сбое (D-2). */
static char *image[XPROCS + 1];
static int restart[XPROCS + 1], nimg;
static char fds[16];
#define RESTARTS 3                     /* перезапусков сервиса плана, не больше */

/* Добавить процесс: образ s и имена names (через запятую, может быть NULL). */
static void add(const char *s, const char *names, int again) {
  if (nimg == XPROCS) { fprintf(stderr, "okcsys: more than %d processes\n", XPROCS); exit(2); }
  nimg++;
  image[nimg] = strdup(s); restart[nimg] = again;
  if (names) bind_names(strdup(names), nimg);
}

/* Запустить процесс k. */
static void start(int k) {
  char num[16];
  pid_t pid;
  xs->procs[k].live = 1;
  fflush(stdout);
  pid = fork();
  if (pid == 0 && strncmp(image[k], "net:", 4) == 0) net_main(k, image[k]);
  if (pid == 0) {
    snprintf(num, sizeof num, "%d", k);
    setenv("OKC_XFD", fds, 1); setenv("OKC_PROC", num, 1);
    execl(image[k], image[k], (char *) NULL);
    perror(image[k]); _exit(127);
  }
  if (pid < 0) { perror("okcsys"); exit(2); }
  xs->procs[k].pid = pid;
}

/* Процесс k кончился с кодом code; результат -- номер процесса, который его заменит (D-2:
   сервис плана упал -- его имена сразу переходят к новому процессу, и клиенты, которые
   соединяются, ждут его, а не получают отказ), или 0. */
static int finish(int k, int code) {
  int k2 = 0;
  if (xs->lock != 0 && xs->lock_owner == k) {   /* умер, держа блокировку */
    xs->lock_owner = -1; xs->lock = 0; futex(&xs->lock, FUTEX_WAKE, 1);
  }
  x_lock();
  xs->procs[k].live = 0;
  if (code != 0 && restart[k] > 0 && nimg < XPROCS) {
    k2 = ++nimg; xs->nprocs = nimg;
    image[k2] = image[k]; restart[k2] = restart[k] - 1;
    for (Name *x = xs->names; x; x = x->next) if (x->server == k) x->server = k2;
  }
  x_reclaim(k);
  x_unlock();
  return k2;
}

/* Слово номер i строки s (слова через пробел) в w; 0 -- слова нет. */
static int word(const char *s, int i, char *w, int n) {
  int k = 0;
  while (*s) {
    while (*s == ' ') s++;
    if (*s == 0) break;
    if (k == i) {
      int j = 0;
      while (*s && *s != ' ' && j < n - 1) w[j++] = *s++;
      w[j] = 0;
      return 1;
    }
    while (*s && *s != ' ') s++;
    k++;
  }
  return 0;
}

/* Образ name версии ver по шаблону pat (%n -- имя, %v -- версия). */
static void image_of(const char *pat, const char *name, const char *ver, char *out, int n) {
  int j = 0;
  for (; *pat && j < n - 64; pat++)
    if (pat[0] == '%' && pat[1] == 'n') { j += snprintf(out + j, n - j, "%s", name); pat++; }
    else if (pat[0] == '%' && pat[1] == 'v') { j += snprintf(out + j, n - j, "%s", ver); pat++; }
    else out[j++] = *pat;
  out[j] = 0;
}

/* Процессы по плану из файла path (строки Deploy.Print, PROCESSES.md, раздел 8): сервис --
   один процесс с именем /svc/Образ, перезапускаемый при сбое; программа -- instances
   процессов. Шарды, реплики, зоны, рост и сроки пока не выполняются (раздел 12). */
static void plan(const char *path, const char *pat) {
  char line[1024], kind[16], name[128], ver[16], key[64], val[128], val2[128], img[512];
  FILE *f = fopen(path, "r");
  if (f == NULL) { perror(path); exit(2); }
  while (fgets(line, sizeof line, f)) {
    int n = 1, svc;
    line[strcspn(line, "\n")] = 0;
    if (!word(line, 0, kind, sizeof kind)) continue;
    if (!word(line, 1, name, sizeof name) || !word(line, 2, ver, sizeof ver)) goto bad;
    svc = strcmp(kind, "service") == 0;
    if (!svc && strcmp(kind, "program") != 0) goto bad;
    for (int i = 3; word(line, i, key, sizeof key); i += 2) {
      if (!word(line, i + 1, val, sizeof val)) goto bad;
      if (strcmp(key, "instances") == 0 && !svc) n = atoi(val);
      else if (strcmp(key, "grow") == 0 || strcmp(key, "deadline") == 0) i++;
      else if (strcmp(key, "bind") == 0) {   /* N-2: пока только имя /svc/Образ */
        char want[160];
        if (!word(line, i + 2, val2, sizeof val2)) goto bad;
        snprintf(want, sizeof want, "/svc/%s", val2);
        if (strcmp(val, want) != 0) {
          fprintf(stderr, "okcsys: bind %s to %s is not supported\n", val, val2);
          exit(2);
        }
        i++;
      }
    }
    image_of(pat, name, ver, img, sizeof img);
    if (svc) {
      char names[160];
      snprintf(names, sizeof names, "/svc/%s", name);
      add(img, names, RESTARTS);
    } else
      for (int k = 0; k < n; k++) add(img, NULL, 0);
  }
  fclose(f);
  return;
bad:
  fprintf(stderr, "okcsys: bad plan line: %s\n", line);
  exit(2);
}

int main(int argc, char **argv) {
  int fd, live, status = 0, st, first = 1;
  char *b;
  struct sigaction sa;
  pid_t pid;
  if (argc >= 2 && strcmp(argv[1], "-plan") == 0) first = 4;
  if (argc < first + (first == 1) || (first == 4 && argc < 4)) {
    fprintf(stderr, "usage: okcsys [-plan file image-pattern] image[=name,+name,...] ...\n");
    return 2;
  }
  fd = memfd_create("okc-xheap", 0);
  if (fd < 0 || ftruncate(fd, XREGION) != 0) { perror("okcsys"); return 2; }
  b = mmap(XBASE, XREGION, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_FIXED_NOREPLACE, fd, 0);
  if (b != XBASE) { perror("okcsys"); return 2; }
  x_setup(b, 1);
  me = 0;
  if (first == 4) plan(argv[2], argv[3]);
  for (int k = first; k < argc; k++) {   /* прокси net:... получает описание целиком */
    char *whole = strdup(argv[k]), *eq = strchr(argv[k], '=');
    if (eq) *eq = 0;
    add(strncmp(whole, "net:", 4) == 0 ? whole : argv[k], eq ? eq + 1 : NULL, 0);
  }
  xs->nprocs = nimg;
  memset(&sa, 0, sizeof sa);
  sa.sa_handler = on_child; sa.sa_flags = SA_RESTART | SA_NOCLDSTOP;
  sigaction(SIGCHLD, &sa, NULL);
  snprintf(fds, sizeof fds, "%d", fd);
  for (int k = 1; k <= nimg; k++) start(k);
  live = nimg;
  while (live > 0) {
    unsigned e = __atomic_load_n(&xs->event, __ATOMIC_SEQ_CST);
    while ((pid = waitpid(-1, &st, WNOHANG)) > 0) {
      int code = WIFEXITED(st) ? WEXITSTATUS(st) : 128 + WTERMSIG(st);
      for (int k = 1; k <= xs->nprocs; k++)
        if (xs->procs[k].pid == pid && xs->procs[k].live) {
          int k2 = finish(k, code);
          if (k2) start(k2); else live--;
          break;
        }
      if (code != 0 && status == 0) status = code;
    }
    if (live == 0) break;
    x_lock();
    if (all_asleep()) {
      /* Ждут только сервисы -- им пора закончиться; иначе взаимная блокировка: первый
         живой процесс, который не простаивающий сервис. */
      int k;
      for (k = 1; k <= xs->nprocs; k++)
        if (xs->procs[k].live && !xs->procs[k].idle) break;
      if (k <= xs->nprocs) { xs->procs[k].deadlock = 1; x_wake_proc(k); }
      else
        for (k = 1; k <= xs->nprocs; k++)
          if (xs->procs[k].live) { xs->procs[k].stop = 1; x_wake_proc(k); }
    }
    x_unlock();
    futex(&xs->event, FUTEX_WAIT, e);
  }
  if (getenv("OKC_XSTAT")) fprintf(stderr, "exchange heap: %ld objects\n", xs->live);
  return status;
}
