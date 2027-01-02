/* Нижняя граница обмена на этой машине (bench.sh): два потока на ядрах 0 и 1 по очереди
   пишут номер круга в свою переменную и ждут его в чужой, активно, без системных вызовов.
   Выделения блока, проверки протокола и планировщика здесь нет. Вывод -- круг в нс. */
#define _GNU_SOURCE
#include <pthread.h>
#include <sched.h>
#include <stdio.h>
#include <time.h>

#define N 1000000

static _Alignas(64) volatile long ping;
static _Alignas(64) volatile long pong;

static void pin(int cpu) {
  cpu_set_t s;
  CPU_ZERO(&s); CPU_SET(cpu, &s);
  pthread_setaffinity_np(pthread_self(), sizeof s, &s);
}

static void *server(void *arg) {
  (void) arg;
  pin(1);
  for (long i = 1; i <= N; i++) {
    while (ping != i) {}
    pong = i;
  }
  return NULL;
}

int main(void) {
  pthread_t t;
  struct timespec a, b;
  pin(0);
  pthread_create(&t, NULL, server, NULL);
  clock_gettime(CLOCK_MONOTONIC, &a);
  for (long i = 1; i <= N; i++) {
    ping = i;
    while (pong != i) {}
  }
  clock_gettime(CLOCK_MONOTONIC, &b);
  pthread_join(t, NULL);
  printf("%.0f\n", ((b.tv_sec - a.tv_sec) * 1e9 + (b.tv_nsec - a.tv_nsec)) / N);
  return 0;
}
