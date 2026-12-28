/* SPDX-License-Identifier: Apache-2.0 */
#include "dualcc/layout.h"
#include <inttypes.h>
#include <stdlib.h>
static void number_id(FILE *d, size_t n) {
    if (n == NONE) {
        fputs("null", d);
    } else {
        fprintf(d, "%zu", n);
    }
}
static void location(Code *c, size_t block, size_t index) {
    fprintf(c->dump, "%zu,", c->f->name->id);
    number_id(c->dump, block);
    fputc(',', c->dump);
    number_id(c->dump, index);
}
static void edge(Code *c, size_t pc, bool comma) {
    fprintf(c->dump, "%s\"%016" PRIx64 "\"", comma ? "," : "", (uint64_t)pc);
}
void dump_group(Code *c, Ins *i, size_t block, size_t index, const char *role, size_t end) {
    FILE *d = c->dump;
    fputs("[\"group\",", d);
    location(c, block, index);
    fprintf(d, ",\"%s\",\"%016" PRIx64 "\",%zu,[", role, (uint64_t)c->pc, end - c->pc);
    if (i) {
        if (i->op == GOTO) {
            edge(c, label_pc(c, i->a), false);
        } else if (i->op == IF) {
            edge(c, label_pc(c, i->b), false);
            edge(c, label_pc(c, i->d), true);
        } else if (i->op == SAVE) {
            edge(c, label_pc(c, i->b), false);
        } else if (i->op == IJUMP) {
            for (size_t j = 0; j < i->args.len; j++) {
                edge(c, label_pc(c, arg(i, j)), j != 0);
            }
        } else if (i->op == SWITCH) {
            edge(c, label_pc(c, i->b), false);
            for (size_t j = 0; j < i->args.len; j++) {
                Edge *e = i->args.data[j];
                edge(c, label_pc(c, e->label), true);
            }
        } else if (i->plan) {
            Pair *p = i->plan;
            if (p->call->name && !p->call->name->contract) {
                edge(c, p->call->name->rva, false);
            }
        }
    }
    fputs("]]\n", d);
    c->lines++;
}
static void row(FILE *d, bool *first, const char *src, size_t id, uint64_t off, const char *dst,
                size_t dest, uint64_t to, size_t bytes) {
    fprintf(d, "%s[\"%s\",%zu,\"%016" PRIx64 "\",\"%s\",%zu,\"%016" PRIx64 "\",%zu,\"none\"]",
            *first ? "" : ",", src, id, off, dst, dest, to, bytes);
    *first = false;
}
void dump_plans(Code *c, Ins *i, size_t block, size_t index) {
    bool ret = i && i->op == RET;
    Pair *pair = (!i || ret) ? c->f->plan : i->plan;
    if (i && i->op == SYS) {
        static const unsigned regs[] = {7, 6, 2, 11, 8, 9};
        const Sys *sys = syscalls + i->value;
        for (size_t h = 0; h < 2; h++) {
            FILE *out = c->dump;
            fputs("[\"plan\",", out);
            location(c, block, index);
            fprintf(out, ",\"%s\",[", h ? "arm64" : "amd64");
            bool first = true;
            for (size_t j = 0; j < sys->count; j++) {
                size_t dest = h ? (same(sys->key, "clone") && j >= 3 ? 7 - j : j) : regs[j];
                row(out, &first, "reg", arg(i, j), 0, "gp", dest, 0, 8);
            }
            row(out, &first, "imm", h ? sys->a : sys->x, 0, "gp", h ? 8 : 0, 0, 8);
            if (!h && sys->count >= 4) {
                row(out, &first, "gp", 11, 0, "gp", 10, 0, 8);
            }
            row(out, &first, "gp", 0, 0, "reg", i->d, 0, 8);
            fputs("]]\n", out);
            c->lines++;
        }
        return;
    }
    if (!pair) {
        return;
    }
    FILE *d = c->dump;
    for (size_t h = 0; h < 2; h++) {
        Plan *p = pair->sides + h;
        fputs("[\"plan\",", d);
        location(c, block, index);
        fprintf(d, ",\"%s\",[", h ? "arm64" : "amd64");
        bool first = true;
        if (p->result.indirect) {
            size_t gp = h ? 8 : gp_id(&p->cur, 0, false);
            uint64_t hidden = h ? (uint64_t)-128 : bank_slot(&p->cur, GP, 0);
            if (!i) {
                row(d, &first, "gp", gp, 0, "fp", 0, hidden, 8);
            } else if (!ret) {
                row(d, &first, "reg", pair->call->d, 0, "gp", gp, 0, 8);
            } else if (!h) {
                row(d, &first, "fp", 0, hidden, "gp", 0, 0, 8);
            }
        }
        for (size_t j = 0; j < (ret ? 1 : p->count); j++) {
            Arg *a = ret ? &p->result : p->args + j;
            Binding *b = i ? NULL : c->f->params.data[j];
            size_t id = b ? b->id : ret ? i->a : arg(pair->call, j);
            const char *kind = b && b->object ? "obj" : "reg";
            for (size_t z = 0; z < a->count; z++) {
                Piece q = a->lane[z];
                const char *native = q.bank == GP ? "gp" : q.bank == VEC ? "vec" : "sp";
                size_t r = q.bank == STACK ? 0
                           : q.bank == VEC ? q.index
                                           : gp_id(&p->cur, q.index, ret);
                size_t off = q.bank == STACK ? q.index : 0;
                if (i) {
                    row(d, &first, kind, id, q.off, native, r, off, q.size);
                } else {
                    row(d, &first, native, r, off, kind, id, q.off, q.size);
                }
            }
        }
        if (i && !ret) {
            if (!h && !p->cur.windows && p->cur.variadic) {
                row(d, &first, "imm", p->cur.fp, 0, "gp", 0, 0, 1);
            }
            if (pair->call->d != NONE) {
                for (size_t j = 0; j < p->result.count; j++) {
                    Piece q = p->result.lane[j];
                    size_t id = q.bank == VEC ? q.index : gp_id(&p->cur, q.index, true);
                    row(d, &first, q.bank == VEC ? "vec" : "gp", id, 0, "reg", pair->call->d, q.off,
                        q.size);
                }
            }
        }
        fputs("]]\n", d);
        c->lines++;
    }
}
static int order(const void *a, const void *b) {
    const Name *x = *(void *const *)a, *y = *(void *const *)b;
    return x->rva < y->rva ? -1 : x->rva > y->rva;
}
static void append(Context *c, Bytes *b, const char *s) {
    put_bytes(c, b, s, strlen(s));
}
void report(Image *im, const char *dir) {
    Context *c = im->c;
    const char *manifest = format(c, "%s/manifest.json", dir),
               *common = format(c, "%s/common.bin", dir);
    no_alias(c, im->d, manifest);
    no_alias(c, im->d, common);
    Bytes text = {.data = im->file.data + im->text, .len = im->length};
    write_file(c, common, text);
    Bytes b = {0};
    append(
        c, &b,
        format(c,
               "{\"magic\":\"DCC1\",\"version\":1,\"os\":\"%s\",\"kind\":\"%s\",\"model\":\"LP64 "
               "little-endian signed-char "
               "binary64-long-double\",\"lengths\":[%zu,%zu],\"machine\":{\"offset\":%zu,\"amd64\":"
               "%u,\"arm64\":%u},\"coverage\":[%zu,%zu],\"differences\":[],\"symbols\":[",
               im->m->os, im->m->kind, im->file.len, im->file.len, im->machine,
               im->win ? 0x8664u : 62u, im->win ? 0xaa64u : 183u, im->text, im->length));
    Vec names = {0};
    for (size_t j = 0; j < im->m->names.len; j++) {
        Name *n = im->m->names.data[j];
        if (n->size) {
            push(c, &names, n);
        }
    }
    if (names.len) {
        qsort(names.data, names.len, sizeof(void *), order);
    }
    for (size_t j = 0; j < names.len; j++) {
        Name *n = names.data[j];
        append(c, &b, format(c, "%s[\"%s\",%zu,%zu]", j ? "," : "", n->text, n->rva, n->size));
    }
    append(c, &b, "],\"imports\":[");
    for (size_t j = 0; j < im->imports.len; j++) {
        Name *n = im->imports.data[j];
        append(c, &b, format(c, "%s[\"%s\",\"%s\"]", j ? "," : "", n->contract->text, n->text));
    }
    append(c, &b, "]}\n");
    write_file(c, manifest, b);
}
