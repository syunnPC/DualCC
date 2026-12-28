/* SPDX-License-Identifier: Apache-2.0 */
#include "internal.h"

enum {
    ALIGNMENT = 16,
    ARENA_SIZE = 64 * 1024,
    SMALL_LOG = 8,
    SMALL_LIMIT = 1 << SMALL_LOG,
    SMALL_BINS = SMALL_LIMIT / ALIGNMENT,
    BIN_COUNT = SMALL_BINS + sizeof(size_t) * CHAR_BIT - SMALL_LOG
};
/* prev/next are physical neighbors within a mapping. before/after link
   free blocks of the same size class, possibly from different mappings. */
typedef struct Block Block;
struct Block {
    Block *prev, *next, *before, *after;
    size_t size, used;
    unsigned free_flag;
};
static Block *bins[BIN_COUNT], *cached;
static size_t bin_index(size_t size) {
    if (size < SMALL_LIMIT) {
        return size / ALIGNMENT;
    }
    size_t index = SMALL_BINS;
    size /= SMALL_LIMIT;
    for (unsigned shift = sizeof(size) * CHAR_BIT / 2; shift; shift /= 2) {
        if (size >> shift) {
            size >>= shift;
            index += shift;
        }
    }
    return index;
}
static void unlink_block(Block *b) {
    if (b == cached) {
        cached = NULL;
    }
    if (b->before) {
        b->before->after = b->after;
    } else {
        bins[bin_index(b->size)] = b->after;
    }
    if (b->after) {
        b->after->before = b->before;
    }
    b->free_flag = 0;
}
static void link_block(Block *b) {
    Block **head = &bins[bin_index(b->size)];
    b->free_flag = 1;
    b->before = NULL;
    b->after = *head;
    if (*head) {
        (*head)->before = b;
    }
    *head = b;
}
static void join_next(Block *b) {
    Block *next = b->next;
    b->size += next->size;
    b->next = next->next;
    if (b->next) {
        b->next->prev = b;
    }
}
static void absorb_free(Block *b) {
    if (b->next && b->next->free_flag) {
        unlink_block(b->next);
        join_next(b);
    }
}
static void split(Block *b, size_t size) {
    if (b->size - size < sizeof(Block) + sizeof(Block *) + ALIGNMENT) {
        return;
    }
    Block *tail = (Block *)((char *)b + size);
    tail->size = b->size - size;
    b->size = size;
    tail->prev = b;
    tail->next = b->next;
    if (tail->next) {
        tail->next->prev = tail;
        absorb_free(tail);
    }
    b->next = tail;
    link_block(tail);
}
static Block *acquire(size_t need) {
    /* Only the first class can contain undersized blocks. */
    for (size_t j = bin_index(need); j < BIN_COUNT; j++) {
        Block *b = bins[j];
        if (b && b->size >= need) {
            unlink_block(b);
            return b;
        }
    }
    size_t bytes = need < ARENA_SIZE ? ARENA_SIZE : need;
    bytes = (bytes + __dc_page - 1) & (0UL - __dc_page);
    long r =
        __dc_result(__dualcc_syscall("mmap", 0, bytes, DC_PROT_RW, DC_MAP_PRIVATE_ANON, -1, 0));
    if (r == -1) {
        return NULL;
    }
    Block *b = (Block *)r;
    b->size = bytes;
    b->prev = b->next = NULL;
    b->free_flag = 0;
    return b;
}
static size_t round_block(size_t n) {
    return (n + ALIGNMENT - 1) & ~(size_t)(ALIGNMENT - 1);
}
static void *allocate(size_t a, size_t n) {
    if (a < ALIGNMENT) {
        a = ALIGNMENT;
    }
    size_t header = round_block(sizeof(Block) + sizeof(Block *)), payload = n ? n : 1;
    if (a > SIZE_MAX / 2 || payload > SIZE_MAX - a - header - __dc_page) {
        errno = DC_NOMEM;
        return NULL;
    }
    Block *b = acquire(header + (a - ALIGNMENT) + round_block(payload));
    if (!b) {
        return NULL;
    }
    uintptr_t p = ((uintptr_t)b + header + a - 1) & (0UL - a);
    ((Block **)p)[-1] = b;
    b->used = n;
    split(b, p - (uintptr_t)b + round_block(payload));
    return (void *)p;
}
void *malloc(size_t n) {
    return allocate(ALIGNMENT, n);
}
void *aligned_alloc(size_t a, size_t n) {
    if (!a || (a & (a - 1)) || n % a) {
        errno = DC_INVAL;
        return NULL;
    }
    return allocate(a, n);
}
void free(void *p) {
    if (!p) {
        return;
    }
    Block *b = ((Block **)p)[-1];
    absorb_free(b);
    if (b->prev && b->prev->free_flag) {
        b = b->prev;
        unlink_block(b);
        join_next(b);
    }
    if (!b->prev && !b->next) {
        if (cached || b->size != ARENA_SIZE) {
            __dualcc_syscall("munmap", b, b->size);
            return;
        }
        cached = b;
    }
    link_block(b);
}
void *calloc(size_t n, size_t size) {
    if (size && n > SIZE_MAX / size) {
        errno = DC_NOMEM;
        return NULL;
    }
    void *p = malloc(n * size);
    if (p) {
        memset(p, 0, n * size);
    }
    return p;
}
void *realloc(void *p, size_t n) {
    if (!p) {
        return malloc(n);
    }
    if (!n) {
        free(p);
        return NULL;
    }
    Block *b = ((Block **)p)[-1];
    size_t off = (unsigned long)p - (unsigned long)b;
    if (n <= SIZE_MAX - off - (ALIGNMENT - 1)) {
        size_t need = round_block(n + off);
        if (b->size < need && b->next && b->next->free_flag && b->size + b->next->size >= need) {
            absorb_free(b);
        }
        if (b->size >= need) {
            split(b, need);
            b->used = n;
            return p;
        }
    }
    void *r = malloc(n);
    if (r) {
        memcpy(r, p, b->used < n ? b->used : n);
        free(p);
    }
    return r;
}
