/* SPDX-License-Identifier: Apache-2.0 */
#include "dualcc/base.h"
#include <stdlib.h>
#include <stdarg.h>

struct Page {
    Page *next;
    size_t used, size;
    _Alignas(max_align_t) unsigned char data[];
};

Context *context_create(void) {
    Context *c = calloc(1, sizeof *c);
    if (!c) {
        fputs("dualcc: out of memory\n", stderr);
        exit(2);
    }
    return c;
}
void context_destroy(Context *c) {
    if (c->input) {
        fclose(c->input);
    }
    for (Stage *s = c->stages; s; s = s->next) {
        if (s->tmp) {
            remove(s->tmp);
        }
    }
    while (c->pages) {
        Page *p = c->pages;
        c->pages = p->next;
        free(p);
    }
    free(c);
}

size_t add_size(Context *c, size_t a, size_t b) {
    if (a > SIZE_MAX - b) {
        fail(c, NULL, "size overflow");
    }
    return a + b;
}
size_t mul_size(Context *c, size_t a, size_t b) {
    if (a && b > SIZE_MAX / a) {
        fail(c, NULL, "size overflow");
    }
    return a * b;
}
size_t align_size(Context *c, size_t n, size_t a) {
    return add_size(c, n, a - 1) & ~(a - 1);
}

void *alloc_array(Context *c, size_t n, size_t size) {
    size_t bytes = align_size(c, mul_size(c, n ? n : 1, size), _Alignof(max_align_t));
    Page *p = c->pages;
    if (!p || p->size - p->used < bytes) {
        size_t cap = bytes < 65536 ? 65536 : bytes;
        p = calloc(1, add_size(c, sizeof *p, cap));
        if (!p) {
            fail(c, NULL, "out of memory");
        }
        p->next = c->pages;
        p->size = cap;
        c->pages = p;
    }
    void *data = p->data + p->used;
    p->used += bytes;
    return data;
}

char *slice(Context *c, const char *p, size_t n) {
    char *s = alloc_array(c, add_size(c, n, 1), 1);
    if (n) {
        memcpy(s, p, n);
    }
    return s;
}

char *format(Context *c, const char *fmt, ...) {
    va_list args;
    va_start(args, fmt);
    int n = vsnprintf(NULL, 0, fmt, args);
    va_end(args);
    if (n < 0) {
        fail(c, NULL, "formatting failed");
    }
    size_t size = add_size(c, (size_t)n, 1);
    char *s = alloc_array(c, size, 1);
    va_start(args, fmt);
    int written = vsnprintf(s, size, fmt, args);
    va_end(args);
    if (written != n) {
        fail(c, NULL, "formatting failed");
    }
    return s;
}
