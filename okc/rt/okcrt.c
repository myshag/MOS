/* Платформа Linux для программ, собранных okc (docs/IR.md, разделы 7 и 8).
   Код программы зависит только от okc_trap, okc_new, okc_gcnew и okc_halt и функций обменной кучи,
   задач и каналов (okcproc.c); остальное здесь -- стандартные модули obc для Linux.
   Стандартные модули obc на C: имена функций из IR задаются метками __asm__("Модуль.Имя").
   Соглашения: открытый массив -- адрес и длина (long); boolean -- unsigned char (0/1);
   var-параметр -- адрес. Форматы вывода повторяют библиотеку obc. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <ucontext.h>
#include <sys/mman.h>
#include <setjmp.h>

#define EXPORT(name) __asm__(name)

void *GC_malloc(size_t);
void *GC_malloc_uncollectable(size_t);
void GC_free(void *);
void GC_init(void);
void GC_add_roots(void *, void *);
void GC_remove_roots(void *, void *);
struct GC_stack_base { void *mem_base; };
int GC_get_stack_base(struct GC_stack_base *);
void GC_set_stackbottom(void *, const struct GC_stack_base *);

/* ---------- ошибки времени выполнения ---------- */

static void x_trap_unlock(void);
static void svc_fault(int code, const char *mod, int line);

void okc_trap(int kind, int code, const char *mod, int line) __attribute__((noreturn));
void okc_trap(int kind, int code, const char *mod, int line) {
  if (kind == 15) { svc_fault(code, mod, line); kind = 1; }   /* предусловие сервиса (V-6) */
  x_trap_unlock();
  fflush(stdout);
  switch (kind) {
  case 1: fprintf(stderr, "Runtime error: assertion failed (%d)", code); break;
  case 2: fprintf(stderr, "Runtime error: array bound error"); break;
  case 3: fprintf(stderr, "Runtime error: null pointer error"); break;
  case 4: fprintf(stderr, "Runtime error: DIV or MOD by zero"); break;
  case 5: fprintf(stderr, "Runtime error: no matching label in CASE statement"); break;
  case 6: fprintf(stderr, "Runtime error: string copy overflows destination\n"); exit(2);
  case 7: fprintf(stderr, "Runtime error: out of memory\n"); exit(2);
  case 9: fprintf(stderr, "Runtime error: function failed to return a result"); break;
  case 10: fprintf(stderr, "Runtime error: linear slot is not empty"); break;
  case 11: fprintf(stderr, "Runtime error: linear value is lost"); break;
  case 12: fprintf(stderr, "Runtime error: message is not allowed by the contract"); break;
  case 13: fprintf(stderr, "Runtime error: unexpected message"); break;
  case 14: fprintf(stderr, "Runtime error: deadlock"); break;
  default: fprintf(stderr, "Runtime error: file is not open\n"); exit(2);
  }
  if (mod && mod[0]) fprintf(stderr, " on line %d in module %s", line, mod);
  fprintf(stderr, "\n");
  exit(2);
}

void okc_halt(int code) { fflush(stdout); exit(code); }

/* okc_new и okc_gcnew слабые: программа может дать свои (Y-2), например точный сборщик
   kernel/KGc.m, который проверяется и на Linux. Здесь корни и описатель типа не нужны:
   Boehm GC находит указатели сам. */
__attribute__((weak)) void *okc_new(long size) {
  void *p = GC_malloc(size > 0 ? (size_t) size : 1);
  if (p == NULL) okc_trap(7, 0, "", 0);
  return p;
}

__attribute__((weak)) void *okc_gcnew(long size, void *desc, void *roots) {
  (void) desc; (void) roots;
  return okc_new(size);
}

/* Сравнение строк Оберона (до 0X или конца массива): <0, 0, >0. */
static int okc_strcmp(const unsigned char *a, long na, const unsigned char *b, long nb) {
  long i = 0;
  for (;;) {
    int x = i < na ? a[i] : 0, y = i < nb ? b[i] : 0;
    if (x != y || x == 0) return x - y;
    i++;
  }
}

static int saved_argc;
static char **saved_argv;

/* ---------- Files ---------- */

typedef struct { FILE *fp; } FileDesc, *File;

File files_stdin EXPORT("Files.stdin");
File files_stdout EXPORT("Files.stdout");
File files_stderr EXPORT("Files.stderr");

static FILE *raw(File f) {
  if (f == NULL || f->fp == NULL) okc_trap(8, 0, "Files", 0);
  return f->fp;
}

static File wrap(FILE *fp) {
  File f;
  if (fp == NULL) return NULL;
  f = okc_new(sizeof(FileDesc)); f->fp = fp; return f;
}

/* Строка Оберона в строку C (не длиннее массива). */
static char *cstr(const char *s, long n) {
  long k = 0; char *r;
  while (k < n && s[k] != 0) k++;
  r = okc_new(k + 1); memcpy(r, s, k); r[k] = 0;
  return r;
}

File Files_Open(const char *name, long nn, const char *mode, long nm) EXPORT("Files.Open");
File Files_Open(const char *name, long nn, const char *mode, long nm) {
  return wrap(fopen(cstr(name, nn), cstr(mode, nm)));
}
File Files_FDOpen(int fd, const char *mode, long nm) EXPORT("Files.FDOpen");
File Files_FDOpen(int fd, const char *mode, long nm) { return wrap(fdopen(fd, cstr(mode, nm))); }
void Files_Close(File f) EXPORT("Files.Close");
void Files_Close(File f) { fclose(raw(f)); f->fp = NULL; }
_Bool Files_Eof(File f) EXPORT("Files.Eof");
_Bool Files_Eof(File f) {
  FILE *fp = raw(f); int c = getc(fp);
  if (c == EOF) return 1;
  ungetc(c, fp); return 0;
}
void Files_Flush(File f) EXPORT("Files.Flush");
void Files_Flush(File f) { fflush(raw(f)); }
void Files_ReadChar(File f, unsigned char *c) EXPORT("Files.ReadChar");
void Files_ReadChar(File f, unsigned char *c) { *c = (unsigned char) getc(raw(f)); }
void Files_WriteInt(File f, int n, int w) EXPORT("Files.WriteInt");
void Files_WriteInt(File f, int n, int w) { fprintf(raw(f), "%*d", w, n); }
void Files_WriteLongInt(File f, long n, int w) EXPORT("Files.WriteLongInt");
void Files_WriteLongInt(File f, long n, int w) { fprintf(raw(f), "%*ld", w, n); }
void Files_WriteReal(File f, float x, int w) EXPORT("Files.WriteReal");
void Files_WriteReal(File f, float x, int w) { fprintf(raw(f), "%#*G", w, x); }
void Files_WriteLongReal(File f, double x, int w) EXPORT("Files.WriteLongReal");
void Files_WriteLongReal(File f, double x, int w) { fprintf(raw(f), "%#*.12G", w, x); }
void Files_WriteFixed(File f, double x, int w, int d) EXPORT("Files.WriteFixed");
void Files_WriteFixed(File f, double x, int w, int d) { fprintf(raw(f), "%*.*f", w, d, x); }
void Files_WriteChar(File f, unsigned char c) EXPORT("Files.WriteChar");
void Files_WriteChar(File f, unsigned char c) { fputc(c, raw(f)); }
void Files_WriteString(File f, const char *s, long n) EXPORT("Files.WriteString");
void Files_WriteString(File f, const char *s, long n) { fprintf(raw(f), "%.*s", (int) n, s); }
void Files_WriteLn(File f) EXPORT("Files.WriteLn");
void Files_WriteLn(File f) { fputc('\n', raw(f)); }
void Files_Seek(File f, int off, int whence) EXPORT("Files.Seek");
void Files_Seek(File f, int off, int whence) { fseek(raw(f), off, whence); }
int Files_Tell(File f) EXPORT("Files.Tell");
int Files_Tell(File f) { return (int) ftell(raw(f)); }

/* ---------- Out и Err ---------- */

#define STREAM(M, F) \
  void M##_Int(int n, int w) EXPORT(#M ".Int"); \
  void M##_Int(int n, int w) { Files_WriteInt(F, n, w); } \
  void M##_Real(float x, int w) EXPORT(#M ".Real"); \
  void M##_Real(float x, int w) { Files_WriteReal(F, x, w); } \
  void M##_LongReal(double x, int w) EXPORT(#M ".LongReal"); \
  void M##_LongReal(double x, int w) { Files_WriteLongReal(F, x, w); } \
  void M##_Fixed(double x, int w, int d) EXPORT(#M ".Fixed"); \
  void M##_Fixed(double x, int w, int d) { Files_WriteFixed(F, x, w, d); } \
  void M##_Char(unsigned char c) EXPORT(#M ".Char"); \
  void M##_Char(unsigned char c) { Files_WriteChar(F, c); } \
  void M##_String(const char *s, long n) EXPORT(#M ".String"); \
  void M##_String(const char *s, long n) { Files_WriteString(F, s, n); } \
  void M##_Ln(void) EXPORT(#M ".Ln"); \
  void M##_Ln(void) { Files_WriteLn(F); }

STREAM(Out, files_stdout)
STREAM(Err, files_stderr)
void Out_LongInt(long n, int w) EXPORT("Out.LongInt");
void Out_LongInt(long n, int w) { Files_WriteLongInt(files_stdout, n, w); }

/* ---------- Conv ---------- */

static long olen(const char *s, long n) { long k = 0; while (k < n && s[k] != 0) k++; return k; }

int Conv_IntVal(const char *s, long n) EXPORT("Conv.IntVal");
int Conv_IntVal(const char *s, long n) { return atoi(cstr(s, n)); }
long Conv_LongIntVal(const char *s, long n) EXPORT("Conv.LongIntVal");
long Conv_LongIntVal(const char *s, long n) { return atoll(cstr(s, n)); }
double Conv_LongRealVal(const char *s, long n) EXPORT("Conv.LongRealVal");
double Conv_LongRealVal(const char *s, long n) { return atof(cstr(s, n)); }
float Conv_RealVal(const char *s, long n) EXPORT("Conv.RealVal");
float Conv_RealVal(const char *s, long n) { return (float) Conv_LongRealVal(s, n); }
void Conv_ConvInt(int v, char *s, long n) EXPORT("Conv.ConvInt");
void Conv_ConvInt(int v, char *s, long n) { snprintf(s, n, "%d", v); }

/* ---------- In ---------- */

unsigned char In_Done EXPORT("In.Done") = 1;

void In_Open(void) EXPORT("In.Open");
void In_Open(void) { In_Done = 1; }
void In_Char(unsigned char *c) EXPORT("In.Char");
void In_Char(unsigned char *c) {
  if (!In_Done) return;
  if (Files_Eof(files_stdin)) In_Done = 0; else Files_ReadChar(files_stdin, c);
}
static int isdig(int c) { return c >= '0' && c <= '9'; }
static int isspc(int c) { return c == ' ' || c == 9 || c == 10; }
static void scan(char *buf, int max, int real) {
  unsigned char c = 0; int i = 0;
  In_Char(&c);
  while (In_Done && isspc(c)) In_Char(&c);
  if (c == '-') { buf[i++] = c; In_Char(&c); }
  if (!isdig(c) && !(real && c == '.')) { In_Done = 0; buf[i] = 0; return; }
  while (In_Done && isdig(c) && i < max - 2) { buf[i++] = c; In_Char(&c); }
  if (real && c == '.') {
    buf[i++] = c; In_Char(&c);
    while (In_Done && isdig(c) && i < max - 2) { buf[i++] = c; In_Char(&c); }
  }
  buf[i] = 0;
}
void In_Int(int *n) EXPORT("In.Int");
void In_Int(int *n) { char b[16]; if (!In_Done) return; scan(b, 16, 0); if (In_Done) *n = atoi(b); }
void In_LongInt(long *n) EXPORT("In.LongInt");
void In_LongInt(long *n) { char b[32]; if (!In_Done) return; scan(b, 32, 0); if (In_Done) *n = atoll(b); }
void In_Real(float *x) EXPORT("In.Real");
void In_Real(float *x) { char b[64]; if (!In_Done) return; scan(b, 64, 1); if (In_Done) *x = atof(b); }
void In_LongReal(double *x) EXPORT("In.LongReal");
void In_LongReal(double *x) { char b[64]; if (!In_Done) return; scan(b, 64, 1); if (In_Done) *x = atof(b); }
void In_Line(unsigned char *s, long n) EXPORT("In.Line");
void In_Line(unsigned char *s, long n) {
  long i = 0; unsigned char c = 0;
  if (!In_Done) return;
  while (i < n - 1) {
    In_Char(&c);
    if (!In_Done || c == 10) break;
    s[i++] = c;
  }
  s[i] = 0;
}

/* ---------- Strings (как в obc; выход за массив -- ошибка индекса) ---------- */

static void chk(long i, long n) { if (i < 0 || i >= n) okc_trap(2, 0, "Strings", 0); }

int Strings_Length(const char *s, long n) EXPORT("Strings.Length");
int Strings_Length(const char *s, long n) { return (int) olen(s, n); }
void Strings_Insert(const char *src0, long ns, int pos, char *dst, long nd) EXPORT("Strings.Insert");
void Strings_Insert(const char *src0, long ns, int pos, char *dst, long nd) {
  char *src = okc_new(ns); long i, n;
  memcpy(src, src0, ns);
  n = olen(src, ns);
  if (pos + n >= nd - 1) { chk(nd - 1, nd); dst[nd - 1] = 0; }
  else {
    i = olen(dst, nd) - pos;
    if (pos + n + i > nd - 1) i = nd - pos - n - 1;
    chk(pos + n + i, nd); dst[pos + n + i] = 0;
    while (i >= 0) { chk(pos + n + i, nd); chk(pos + i, nd); dst[pos + n + i] = dst[pos + i]; i--; }
  }
  i = 0;
  while (1) {
    chk(i, ns);
    if (src[i] == 0 || pos + i >= nd - 1) break;
    chk(pos + i, nd); dst[pos + i] = src[i]; i++;
  }
}
void Strings_Append(const char *src, long ns, char *dst, long nd) EXPORT("Strings.Append");
void Strings_Append(const char *src, long ns, char *dst, long nd) {
  Strings_Insert(src, ns, (int) olen(dst, nd), dst, nd);
}
void Strings_Delete(char *src, long ns, int pos, int n) EXPORT("Strings.Delete");
void Strings_Delete(char *src, long ns, int pos, int n) {
  long m = olen(src, ns), i = 0;
  if (pos + n >= m) { chk(pos, ns); src[pos] = 0; return; }
  while (chk(pos + n + i, ns), src[pos + n + i] != 0) { chk(pos + i, ns); src[pos + i] = src[pos + n + i]; i++; }
  chk(pos + i, ns); src[pos + i] = 0;
}
void Strings_Replace(const char *src, long ns, int pos, char *dst, long nd) EXPORT("Strings.Replace");
void Strings_Replace(const char *src, long ns, int pos, char *dst, long nd) {
  Strings_Delete(dst, nd, pos, (int) olen(src, ns));
  Strings_Insert(src, ns, pos, dst, nd);
}
void Strings_Extract(const char *src, long ns, int pos, int n, char *dst, long nd) EXPORT("Strings.Extract");
void Strings_Extract(const char *src, long ns, int pos, int n, char *dst, long nd) {
  long i = 0;
  while (chk(pos + i, ns), src[pos + i] != 0 && i < n && i < nd - 1) { chk(i, nd); dst[i] = src[pos + i]; i++; }
  chk(i, nd); dst[i] = 0;
}
int Strings_Pos(const char *pat, long np, const char *text, long nt, int pos) EXPORT("Strings.Pos");
int Strings_Pos(const char *pat, long np, const char *text, long nt, int pos) {
  long i = pos, j;
  for (;;) {
    j = 0;
    while (chk(j, np), chk(i + j, nt), pat[j] == text[i + j] && pat[j] != 0) j++;
    if (pat[j] == 0) return (int) i;
    if (text[i + j] == 0) return -1;
    i++;
  }
}
void Strings_Cap(char *s, long n) EXPORT("Strings.Cap");
void Strings_Cap(char *s, long n) {
  long i = 0;
  while (chk(i, n), s[i] != 0) { if (s[i] >= 'a' && s[i] <= 'z') s[i] -= 32; i++; }
}
int Strings_Compare(const unsigned char *s, long ns, const unsigned char *t, long nt) EXPORT("Strings.Compare");
int Strings_Compare(const unsigned char *s, long ns, const unsigned char *t, long nt) {
  return okc_strcmp(s, ns, t, nt);
}

/* ---------- Math, MathL ---------- */

#define MATH(M, T, S) \
  T M##_Sqrt(T x) EXPORT(#M ".Sqrt"); T M##_Sqrt(T x) { return sqrt##S(x); } \
  T M##_Sin(T x) EXPORT(#M ".Sin"); T M##_Sin(T x) { return sin##S(x); } \
  T M##_Cos(T x) EXPORT(#M ".Cos"); T M##_Cos(T x) { return cos##S(x); } \
  T M##_Tan(T x) EXPORT(#M ".Tan"); T M##_Tan(T x) { return tan##S(x); } \
  T M##_Arctan(T x) EXPORT(#M ".Arctan"); T M##_Arctan(T x) { return atan##S(x); } \
  T M##_Arctan2(T y, T x) EXPORT(#M ".Arctan2"); T M##_Arctan2(T y, T x) { return atan2##S(y, x); } \
  T M##_Exp(T x) EXPORT(#M ".Exp"); T M##_Exp(T x) { return exp##S(x); } \
  T M##_Ln(T x) EXPORT(#M ".Ln"); T M##_Ln(T x) { return log##S(x); } \
  T M##_Power(T x, T y) EXPORT(#M ".Power"); T M##_Power(T x, T y) { return pow##S(x, y); }

MATH(Math, float, f)
MATH(MathL, double, )

/* ---------- Bit, Args, Random, Timer ---------- */

int Bit_And(int x, int y) EXPORT("Bit.And"); int Bit_And(int x, int y) { return x & y; }
int Bit_Or(int x, int y) EXPORT("Bit.Or"); int Bit_Or(int x, int y) { return x | y; }
int Bit_Xor(int x, int y) EXPORT("Bit.Xor"); int Bit_Xor(int x, int y) { return x ^ y; }
int Bit_Not(int x) EXPORT("Bit.Not"); int Bit_Not(int x) { return ~x; }

int Args_argc EXPORT("Args.argc");

static void setstr(char *s, long n, const char *t) {
  long k = (long) strlen(t);
  if (k >= n) okc_trap(6, 0, "Args", 0);
  memcpy(s, t, k + 1);
}
void Args_GetArg(int i, char *s, long n) EXPORT("Args.GetArg");
void Args_GetArg(int i, char *s, long n) { setstr(s, n, 0 <= i && i < saved_argc ? saved_argv[i] : ""); }
void Args_GetEnv(const char *name, long nn, char *s, long n) EXPORT("Args.GetEnv");
void Args_GetEnv(const char *name, long nn, char *s, long n) {
  const char *t = getenv(cstr(name, nn));
  setstr(s, n, t == NULL ? "" : t);
}

#define RM 0x7FFFFFFF
#define RA 48271
static int seed = 31415926;
int Random_Random(void) EXPORT("Random.Random");
int Random_Random(void) {
  int q = RM / RA, r = RM % RA, v = RA * (seed % q) - r * (seed / q);
  v %= RM; if (v < 0) v += RM;
  seed = v; return seed;
}
float Random_Uniform(void) EXPORT("Random.Uniform");
float Random_Uniform(void) { return (float) (Random_Random() / ((double) (RM - 1) + 1.0)); }
int Random_Roll(int n) EXPORT("Random.Roll");
int Random_Roll(int n) { long v = (long) n * Random_Random(); return (int) (v / ((long) (RM - 1) + 1)); }
void Random_Randomize(void) EXPORT("Random.Randomize");
void Random_Randomize(void) {
  seed = (int) (time(NULL) % RM);
  Random_Random(); Random_Random(); Random_Random();
}
int Timer_Now(void) EXPORT("Timer.Now");
int Timer_Now(void) { return (int) (clock() / (CLOCKS_PER_SEC / 1000)); }

#include "okcproc.c"

/* ---------- запуск ---------- */

void okc_main(void);   /* тела модулей программы в порядке импорта (из IR) */

/* Ждать, пока кончатся задачи (K-4); слабая: задачи ядра kernel/KTask.m дают свою. */
__attribute__((weak)) void okc_join(void) { tasks_join(); }

int main(int argc, char **argv) {
  GC_init();
  saved_argc = argc; saved_argv = argv; Args_argc = argc;
  files_stdin = wrap(stdin); files_stdout = wrap(stdout); files_stderr = wrap(stderr);
  tasks_init();
  okc_main();
  okc_join();
  fflush(stdout);
  return 0;
}
