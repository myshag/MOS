/* Заглушки сборщика Boehm для замера под valgrind (bench.sh): под valgrind сборщик не
   работает. Память только выделяется calloc; для одного прогона okc этого хватает. */
#include <stdlib.h>

struct GC_stack_base { void *mem_base; };

void *GC_malloc(size_t n) { return calloc(1, n); }
void *GC_malloc_uncollectable(size_t n) { return calloc(1, n); }
void GC_free(void *p) { free(p); }
void GC_init(void) {}
void GC_add_roots(void *lo, void *hi) { (void) lo; (void) hi; }
void GC_remove_roots(void *lo, void *hi) { (void) lo; (void) hi; }
int GC_get_stack_base(struct GC_stack_base *sb) { sb->mem_base = NULL; return 0; }
void GC_set_stackbottom(void *t, const struct GC_stack_base *sb) { (void) t; (void) sb; }
