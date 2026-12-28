/* SPDX-License-Identifier: Apache-2.0 */
#ifndef DUALCC_BASE_H
#define DUALCC_BASE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <setjmp.h>
#include <string.h>

enum { STACK_ALIGNMENT = 16, ELF_SEGMENT_ALIGNMENT = 65536, PE_SECTION_ALIGNMENT = 4096 };
typedef struct Page Page;
typedef struct Stage Stage;
struct Stage {
    const char *path, *tmp;
    Stage *next;
};
typedef struct Context {
    Stage *stages;
    Page *pages;
    void *primitives;
    jmp_buf abort;
    FILE *input;
    int status;
} Context;
typedef struct {
    void **data;
    size_t len, cap;
} Vec;
typedef struct {
    unsigned char *data;
    size_t len, cap;
} Bytes;
typedef struct {
    const char *key;
    void *value;
} Entry;
typedef struct {
    Entry *table;
    size_t len, cap;
} Map;
typedef struct Loc Loc;
struct Loc {
    const char *file;
    size_t line, column;
    const Loc *include, *expansion;
    const char *macro;
};

Context *context_create(void);
void context_destroy(Context *c);
_Noreturn void fail(Context *c, const Loc *at, const char *format, ...);
_Noreturn void io_error(Context *c, const char *path);
size_t add_size(Context *c, size_t a, size_t b);
size_t mul_size(Context *c, size_t a, size_t b);
size_t align_size(Context *c, size_t n, size_t a);
void *alloc_array(Context *c, size_t n, size_t size);
#define NEW(c, T) ((T *)alloc_array((c), 1, sizeof(T)))
char *slice(Context *c, const char *p, size_t n);
char *format(Context *c, const char *fmt, ...);
void push(Context *c, Vec *v, void *item);
void *pop(Vec *v);
void *last(const Vec *v);
void extend(Context *c, Vec *dst, const Vec *src);
void put_bytes(Context *c, Bytes *b, const void *data, size_t n);
void put_le(Context *c, Bytes *b, uint64_t value, size_t width);
char *finish(Context *c, Bytes *b);
void *get(const Map *m, const char *key);
void set(Context *c, Map *m, const char *key, void *value);
static inline bool same(const char *a, const char *b) {
    return strcmp(a, b) == 0;
}
#endif
