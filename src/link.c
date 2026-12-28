/* SPDX-License-Identifier: Apache-2.0 */
#include "dualcc/image.h"
#include "libc.h"
static bool unprototyped(const char *model) {
    return model && *model == 'f' && model[strlen(model) - 1] == '?';
}
static bool model_matches(Name *left, Name *right) {
    const char *a = left->model, *b = right->model;
    if (!a || !b || same(a, b)) {
        return true;
    }
    if (*a == 'f' && *b == 'f' && unprototyped(a) != unprototyped(b)) {
        Name *proto = unprototyped(a) ? right : left;
        const char *plain = proto == left ? b : a;
        size_t n = strlen(plain) - 1;
        /* Only the outermost suffix marks an unspecified parameter list.
           A return type can itself contain a pointer to a function. */
        if (strncmp(plain, proto->model, n) || (proto->model[n] != ',' && proto->model[n] != ')') ||
            !proto->sig || proto->sig->variadic) {
            return false;
        }
        for (size_t i = 0; i < proto->sig->params.len; i++) {
            IRType *t = proto->sig->params.data[i];
            if (t == i8 || t == i16 || t == f32) {
                return false;
            }
        }
        return true;
    }
    if (*a == 'a' && *b == 'a' && (a[1] == '0' || b[1] == '0')) {
        const char *x = strchr(a, '.'), *y = strchr(b, '.');
        return x && y && same(x, y);
    }
    return false;
}
static void combine(Context *c, Name *to, Name *n) {
    bool def = n->fn || n->global, old = to->fn || to->global;
    if (old || to->contract) {
        if (to->data != n->data || to->tls != n->tls || !model_matches(to, n) ||
            (!n->data && (!sig_matches(to->sig, n->sig) || !sig_matches(n->sig, to->sig)))) {
            fail(c, NULL, "conflicting types for %s", to->text);
        }
        if (old && def && !n->tentative && !to->tentative) {
            fail(c, NULL, "duplicate definition of %s", n->text);
        }
        if (old && def && to->global && n->global && to->global->size != n->global->size) {
            fail(c, NULL, "incompatible global sizes for %s", n->text);
        }
    }
    if (to->global && n->global && n->global->align > to->global->align) {
        to->global->align = n->global->align;
    }
    if (!def && to->contract && unprototyped(n->model) && !unprototyped(to->model)) {
        return;
    }
    if (!old || (def && to->tentative)) {
        Name *contract = to->contract;
        size_t align = to->global ? to->global->align : 0;
        to->global = n->global;
        to->fn = n->fn;
        to->sig = n->sig;
        to->tentative = n->tentative;
        to->tls = n->tls;
        to->model = n->model;
        to->data = n->data;
        to->contract = def ? NULL : contract;
        if (to->global && align > to->global->align) {
            to->global->align = align;
        }
        if (to->fn) {
            to->fn->name = to;
        }
    }
}
static void merge(Module *m, Module *u, size_t index) {
    Context *c = m->c;
    for (size_t j = 0; j < u->layouts.len; j++) {
        IRType *t = u->layouts.data[j];
        t->id = m->layouts.len;
        push(c, &m->layouts, t);
    }
    for (size_t j = 0; j < u->sigs.len; j++) {
        Sig *s = u->sigs.data[j];
        s->id = m->sigs.len;
        push(c, &m->sigs, s);
    }
    for (size_t j = 0; j < u->names.len; j++) {
        Name *n = u->names.data[j];
        if (!n->contract && !n->global && !n->fn) {
            continue;
        }
        const char *key = *n->text == '.' ? format(c, ".%zu%s", index, n->text) : n->text;
        Name *v = n->resolved = ir_name(m, key);
        combine(c, v, n);
        if (n->contract && !v->fn && !v->global) {
            v->contract = ir_name(m, n->contract->text);
        }
        v->used |= n->used;
    }
    for (size_t j = 0; j < u->names.len; j++) {
        Name *n = u->names.data[j];
        if (n->global) {
            for (size_t z = 0; z < n->global->fixes.len; z++) {
                Fix *v = n->global->fixes.data[z];
                v->name = v->name->resolved;
            }
        }
        if (n->fn) {
            for (size_t z = 0; z < n->fn->blocks.len; z++) {
                Block *b = n->fn->blocks.data[z];
                for (size_t k = 0; k < b->ins.len; k++) {
                    Ins *i = b->ins.data[k];
                    if (i->name) {
                        i->name = i->name->resolved;
                    }
                }
            }
        }
    }
}
static Name *defined(Module *m, const char *s) {
    Name *n = get(&m->table, s);
    return n && n->fn ? n : NULL;
}
static void helpers(Module *m, const char *root, size_t index) {
    bool mem = false, fp = false;
    for (size_t j = 0; j < m->names.len; j++) {
        Name *n = m->names.data[j];
        if (!n->fn) {
            continue;
        }
        for (size_t z = 0; z < n->fn->blocks.len; z++) {
            Block *b = n->fn->blocks.data[z];
            for (size_t k = 0; k < b->ins.len; k++) {
                Ins *i = b->ins.data[k];
                const char *key = helper_name(m->c, n->fn, i);
                if (key) {
                    if (i->op == COPY || i->op == FILL) {
                        mem = true;
                    } else {
                        fp = true;
                    }
                }
            }
        }
    }
    for (size_t j = 0; j < 2; j++) {
        if (j ? !fp : !mem) {
            continue;
        }
        const char *path = format(m->c, "%s/runtime/%s.c", root, j ? "float" : "memory");
        PPOptions pp = {.sysroot = root};
        Unit *u = frontend(m->c, &pp, path);
        Module *lib = ir_build(m->c, u, m->os, true);
        ir_check(lib);
        merge(m, lib, index + j);
    }
}
static Name *external(Module *m, const char *s, const char *contract) {
    Name *n = ir_name(m, s);
    if (n->fn || n->global) {
        fail(m->c, NULL, "reserved symbol %s", s);
    }
    if (!n->sig) {
        n->sig = ir_sig(m, NULL);
    }
    n->contract = ir_name(m, contract);
    n->used = true;
    return n;
}
static Module *library_unit(Module *m, Driver *d, const char *stem_name) {
    Context *c = m->c;
    const char *root = d->pp.sysroot;
    if (!d->stdlib_source) {
        const char *obj = format(c, "%s/build/stdlib/%s.dco", root, stem_name);
        FILE *file = fopen(obj, "rb");
        if (file) {
            fclose(file);
            Module *u = ir_read(c, read_file(c, obj), m->os);
            if (!same(u->kind, "auto")) {
                fail(c, NULL, "invalid library unit %s", obj);
            }
            return u;
        }
    }
    PPOptions pp = {.sysroot = root, .bundled_only = true};
    const char *path = format(c, "%s/stdlib/src/%s.c", root, stem_name);
    Module *u = ir_build(c, frontend(c, &pp, path), m->os, false);
    ir_check(u);
    return u;
}

static const char *hosted_unit(const char *name) {
    size_t lo = 0, hi = sizeof hosted_symbols / sizeof *hosted_symbols;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        int cmp = strcmp(name, hosted_symbols[mid].symbol);
        if (!cmp) {
            return hosted_symbols[mid].unit;
        }
        if (cmp < 0) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    return NULL;
}
static void enqueue(Module *m, Vec *queue, Name *n) {
    if (n && !n->live) {
        n->live = true;
        push(m->c, queue, n);
    }
}
/* Keep every user definition. Follow direct references, address constants and
   data relocations into the library in the same order for source and DCC1. */
static size_t hosted(Module *m, Driver *d, size_t index, Name *main_fn) {
    Vec queue = {0};
    for (size_t i = 0; i < m->names.len; i++) {
        Name *n = m->names.data[i];
        if (n->fn || n->global) {
            enqueue(m, &queue, n);
        }
    }
    if (main_fn->sig->result != i32 ||
        (main_fn->sig->fixed != 0 &&
         (main_fn->sig->fixed != 2 || main_fn->sig->params.data[0] != i32 ||
          main_fn->sig->params.data[1] != ptr))) {
        fail(m->c, NULL, "invalid hosted main signature");
    }
    merge(m, library_unit(m, d, main_fn->sig->fixed ? "args" : "entry"), index++);
    enqueue(m, &queue, defined(m, "__dualcc_crt_start"));
    for (size_t i = 0; i < queue.len; i++) {
        Name *n = queue.data[i];
        if (n->contract) {
            const char *unit = hosted_unit(n->text);
            if (unit) {
                merge(m, library_unit(m, d, unit), index++);
            }
        }
        if (n->global) {
            for (size_t j = 0; j < n->global->fixes.len; j++) {
                Fix *fix = n->global->fixes.data[j];
                enqueue(m, &queue, fix->name);
            }
        }
        if (n->fn) {
            for (size_t j = 0; j < n->fn->blocks.len; j++) {
                Block *b = n->fn->blocks.data[j];
                for (size_t k = 0; k < b->ins.len; k++) {
                    Ins *ins = b->ins.data[k];
                    enqueue(m, &queue, ins->name);
                }
            }
        }
    }
    for (size_t j = 0; j < m->names.len; j++) {
        Name *n = m->names.data[j];
        if (!n->live) {
            n->fn = NULL;
            n->global = NULL;
            n->tentative = false;
            n->used = false;
            n->contract = NULL;
        }
    }
    return index;
}

void link_units(Context *c, Driver *d, Vec *modules, const char *root) {
    Module *m = new_module(c, d->target);
    for (size_t j = 0; j < modules->len; j++) {
        Module *u = modules->data[j];
        if (!same(u->kind, "auto")) {
            fail(c, NULL, "expected relocatable DCC1 input");
        }
        merge(m, u, j);
    }

    Image image = {.c = c, .d = d, .m = m, .win = m->windows}, *im = &image;
    im->main = defined(m, "main");
    im->crt = defined(m, "__dualcc_crt_start");
    im->shared = same(d->kind, "shared") || (same(d->kind, "auto") && !im->main);
    size_t index = modules->len;
    if (!d->nostdlib && !im->win && !im->shared && im->main && !im->crt) {
        index = hosted(m, d, index, im->main);
        im->crt = defined(m, "__dualcc_crt_start");
    }
    helpers(m, root, index);
    m->kind = im->shared ? "shared" : "exe";
    if (im->shared && d->pie) {
        fail(c, NULL, "PIE requires executable");
    }
    if (!im->shared && !im->main && !im->crt) {
        fail(c, NULL, "missing definition of main");
    }
    if (!im->shared && im->crt) {
        Sig *sig = im->crt->sig;
        if (sig->fixed != 1 || sig->params.data[0] != ptr || sig->variadic ||
            (sig->result && sig->result != i32)) {
            fail(c, NULL, "__dualcc_crt_start must take one pointer and return int or void");
        }
    }
    im->biased = im->shared || d->pie;
    im->base_name = d->name ? d->name : stem(c, d->inputs.data[0]);
    if (!*im->base_name || strpbrk(im->base_name, "/\\") || same(im->base_name, ".") ||
        same(im->base_name, "..")) {
        fail(c, NULL, "invalid output name");
    }
    if (!im->win || !im->shared) {
        im->start = external(m, im->shared ? "__dualcc_init" : "_start", "D.start");
        im->start->special = true;
        if (!im->shared) {
            m->entry = im->start;
        }
    }
    bool halt = false;
    for (size_t j = 0; j < m->names.len; j++) {
        Name *n = m->names.data[j];
        if (!n->fn) {
            continue;
        }
        for (size_t k = 0; k < n->fn->blocks.len; k++) {
            Block *b = n->fn->blocks.data[k];
            Ins *term = last(&b->ins);
            halt |= term->op == HALT;
        }
    }
    if (im->win && (!im->shared || halt)) {
        im->exit = external(m, "ExitProcess", "kernel32.dll");
    }
    for (size_t j = 0; j < m->names.len; j++) {
        Name *n = m->names.data[j];
        if (n->tls && im->shared) {
            fail(c, NULL, "foreign thread-local storage is unavailable");
        }
        if (n->contract && !n->special) {
            if (!n->used) {
                n->contract = NULL;
                continue;
            }
            if (!im->win && same(n->text, "__dualcc_sigreturn") && !n->data) {
                n->special = true;
                n->contract = ir_name(m, "D.sigreturn");
            } else if (im->win && (!n->data || get(&d->pe_imports, n->text))) {
                const char *dll = get(&d->pe_imports, n->text);
                n->contract = ir_name(m, dll ? dll : default_pe_dll(n->text));
                push(c, &im->imports, n);
            } else {
                fail(c, NULL, "undefined symbol %s", n->text);
            }
        }
        if (im->shared && (n->fn || n->global) && *n->text != '.' && strncmp(n->text, "D.", 2)) {
            push(c, &im->exports, n);
        }
    }
    ir_check(m);
    if (d->dump_ir) {
        write_file(c, d->dump_ir, ir_dump(m));
    }
    build_image(im);
}
