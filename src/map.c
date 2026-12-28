/* SPDX-License-Identifier: Apache-2.0 */
#include "dualcc/base.h"
static Entry *slot(const Map *m, const char *key) {
    uint64_t h = UINT64_C(14695981039346656037);
    for (const unsigned char *p = (const unsigned char *)key; *p; p++) {
        h = (h ^ *p) * UINT64_C(1099511628211);
    }
    size_t i = h & (m->cap - 1);
    while (m->table[i].key && !same(key, m->table[i].key)) {
        i = (i + 1) & (m->cap - 1);
    }
    return m->table + i;
}
void *get(const Map *m, const char *key) {
    return m->cap ? slot(m, key)->value : NULL;
}
void set(Context *c, Map *m, const char *key, void *value) {
    if (m->len >= m->cap / 2) {
        Map old = *m;
        m->cap = m->cap ? mul_size(c, m->cap, 2) : 8;
        m->table = alloc_array(c, m->cap, sizeof(Entry));
        for (size_t i = 0; i < old.cap; i++) {
            Entry e = old.table[i];
            if (e.key) {
                *slot(m, e.key) = e;
            }
        }
    }
    Entry *e = slot(m, key);
    if (!e->key) {
        m->len++;
    }
    *e = (Entry){key, value};
}
