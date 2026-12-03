/* okcsys -- пускач процессов Оберона-К на Linux (PROCESSES.md, раздел 2; docs/IR.md, раздел 8).

   okcsys образ[=имя,+имя...] ...

   Создаёт общую область обменной кучи (memfd) и отображает её по адресу XBASE, привязывает
   перечисленные имена к процессам (N-1: привязки задаёт окружение, а не программа) и
   запускает каждый образ отдельным процессом ОС (OKC_XFD -- файл области, OKC_PROC -- номер
   процесса). Затем ждёт: когда процесс кончается (выход, halt или ловушка), освобождает его
   объекты обменной кучи, закрывает его концы каналов и снимает его имена (K-4) -- собеседники
   видят закрытый канал. Если все живые процессы спят, это взаимная блокировка (K-19): пускач
   будит первый из них с отметкой deadlock, и тот кончается ловушкой; если ждут только
   сервисы (запросов больше не будет), он велит им закончиться. Код возврата -- код
   первого процесса, кончившегося неудачно, иначе 0. Образ с +имя -- новая версия сервера
   имени: она забирает имя у работающей в точке покоя, с состоянием и разговорами (D-5). */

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

/* Процесс k кончился. */
static void finish(int k) {
  if (xs->lock != 0 && xs->lock_owner == k) {   /* умер, держа блокировку */
    xs->lock_owner = -1; xs->lock = 0; futex(&xs->lock, FUTEX_WAKE, 1);
  }
  x_lock();
  xs->procs[k].live = 0;
  x_reclaim(k);
  x_unlock();
}

int main(int argc, char **argv) {
  int fd, live, status = 0, st;
  char *b, num[16], fds[16];
  struct sigaction sa;
  pid_t pid;
  if (argc < 2 || argc - 1 > XPROCS) {
    fprintf(stderr, "usage: okcsys image[=name,+name,...] ... (at most %d)\n", XPROCS);
    return 2;
  }
  fd = memfd_create("okc-xheap", 0);
  if (fd < 0 || ftruncate(fd, XREGION) != 0) { perror("okcsys"); return 2; }
  b = mmap(XBASE, XREGION, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_FIXED_NOREPLACE, fd, 0);
  if (b != XBASE) { perror("okcsys"); return 2; }
  x_setup(b, 1);
  me = 0; xs->nprocs = argc - 1;
  char *spec[XPROCS + 1];
  for (int k = 1; k < argc; k++) {
    char *eq = strchr(argv[k], '=');
    spec[k] = strncmp(argv[k], "net:", 4) == 0 ? strdup(argv[k]) : NULL;
    if (eq) { *eq = 0; bind_names(eq + 1, k); }
  }
  memset(&sa, 0, sizeof sa);
  sa.sa_handler = on_child; sa.sa_flags = SA_RESTART | SA_NOCLDSTOP;
  sigaction(SIGCHLD, &sa, NULL);
  snprintf(fds, sizeof fds, "%d", fd);
  fflush(stdout);
  for (int k = 1; k < argc; k++) {
    xs->procs[k].live = 1;
    pid = fork();
    if (pid == 0 && spec[k]) net_main(k, spec[k]);
    if (pid == 0) {
      snprintf(num, sizeof num, "%d", k);
      setenv("OKC_XFD", fds, 1); setenv("OKC_PROC", num, 1);
      execl(argv[k], argv[k], (char *) NULL);
      perror(argv[k]); _exit(127);
    }
    if (pid < 0) { perror("okcsys"); return 2; }
    xs->procs[k].pid = pid;
  }
  live = argc - 1;
  while (live > 0) {
    unsigned e = __atomic_load_n(&xs->event, __ATOMIC_SEQ_CST);
    while ((pid = waitpid(-1, &st, WNOHANG)) > 0) {
      int code = WIFEXITED(st) ? WEXITSTATUS(st) : 128 + WTERMSIG(st);
      for (int k = 1; k <= xs->nprocs; k++)
        if (xs->procs[k].pid == pid && xs->procs[k].live) { finish(k); live--; }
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
