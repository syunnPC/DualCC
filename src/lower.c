/* SPDX-License-Identifier: Apache-2.0 */
#include "dualcc/layout.h"
#include <inttypes.h>
#include <stdlib.h>

static int by_value(const void *a, const void *b) {
    const Edge *x = *(void *const *)a, *y = *(void *const *)b;
    return x->value < y->value ? -1 : x->value > y->value;
}
static size_t temporary(Context *c, Function *f, IRType *type) {
    push(c, &f->regs, type);
    return f->regs.len - 1;
}
static void primitive_op(Context *c, Block *block, Ins instruction) {
    Ins *i = NEW(c, Ins);
    *i = instruction;
    push(c, &block->ins, i);
}
/* Synthetic labels follow the source blocks. Each failed comparison has an
   explicit successor, including the final transfer to the default case. */
static void normalize(Context *c, Function *f) {
    size_t original = f->blocks.len;
    for (size_t j = 0; j < original; j++) {
        Block *b = f->blocks.data[j];
        Vec input = b->ins;
        b->ins = (Vec){0};
        for (size_t z = 0; z < input.len; z++) {
            Ins *i = input.data[z];
            if (i->op == SWITCH) {
                if (i->args.len) {
                    qsort(i->args.data, i->args.len, sizeof(void *), by_value);
                }
                for (size_t k = 0; k < i->args.len; k++) {
                    Edge *e = i->args.data[k];
                    size_t key = temporary(c, f, regtype(f, i->a)), cond = temporary(c, f, i32);
                    Block *next = NEW(c, Block);
                    next->id = f->blocks.len;
                    push(c, &f->blocks, next);
                    primitive_op(c, b, (Ins){.op = CONST, .d = key, .value = e->value});
                    primitive_op(c, b,
                                 (Ins){.op = ICMP, .sub = "eq", .d = cond, .a = i->a, .b = key});
                    primitive_op(c, b, (Ins){.op = IF, .d = next->id, .a = cond, .b = e->label});
                    b = next;
                }
                primitive_op(c, b, (Ins){.op = GOTO, .a = i->b});
            } else if (i->op == UN && same(i->sub, "fneg")) {
                IRType *t = regtype(f, i->a) == f32 ? i32 : i64;
                size_t bits = temporary(c, f, t), sign = temporary(c, f, t),
                       result = temporary(c, f, t);
                primitive_op(c, b, (Ins){.op = CAST, .sub = "bits", .d = bits, .a = i->a});
                primitive_op(
                    c, b, (Ins){.op = CONST, .d = sign, .value = UINT64_C(1) << (t->size * 8 - 1)});
                primitive_op(c, b,
                             (Ins){.op = BIN, .sub = "xor", .d = result, .a = bits, .b = sign});
                primitive_op(c, b, (Ins){.op = CAST, .sub = "bits", .d = i->d, .a = result});
            } else {
                push(c, &b->ins, i);
            }
        }
    }
}
static void body(Code *c, Ins *i) {
    size_t a = i->a, b = i->b, d = i->d;
    const char *s = i->sub;
    if (i->plan) {
        call_op(c, i);
        return;
    }
    switch (i->op) {
        case CONST:
            k(c, i->value);
            break;
        case MOV:
            read_reg(c, a);
            break;
        case LOCAL: {
            Object *o = c->f->objects.data[a];
            local_address(c, o, i->value);
            break;
        }
        case SYMBOL:
            address(c, i->name->rva + i->value);
            if (i->name->contract && !i->name->special) {
                memaddr(c);
                access_mem(c, 8, false);
            } else {
                to_v(c);
            }
            break;
        case CAST:
            read_reg(c, a);
            if (same(s, "sext")) {
                norm(c, regtype(c->f, a)->size, true);
            }
            break;
        case UN:
            read_reg(c, a);
            arithmetic_op(c, s);
            break;
        case BIN:
        case ICMP:
        case OFFSET: {
            if (i->op == OFFSET) {
                s = "add";
            }
            bool shift = same(s, "ashr");
            bool sign = shift || same(s, "sdiv") || same(s, "srem") || (i->op == ICMP && *s == 's');
            two(c, slot(a), slot(b), regtype(c->f, a)->size, sign, shift);
            if (i->op == ICMP) {
                comparison(c, s);
            } else {
                arithmetic_op(c, s);
            }
            break;
        }
        case LOAD:
            pointer_reg(c, a);
            memaddr(c);
            access_mem(c, regtype(c->f, d)->size, false);
            break;
        case STORE:
            transfer(c, slot(b));
            pointer_reg(c, a);
            memaddr(c);
            access_mem(c, regtype(c->f, b)->size, true);
            return;
        case SYS:
            sys_op(c, i);
            return;
        case VASTART:
        case VAARG:
        case VACOPY:
        case VAEND:
            variadic(c, i);
            return;
        case ENV:
        case SAVE:
        case RESTORE:
            effect(c, i);
            return;
        case GOTO:
            jump_to(c, label_pc(c, a));
            return;
        case IF:
            transfer(c, slot(a));
            conditional_jump(c, label_pc(c, b), label_pc(c, d));
            return;

        case IJUMP:
            if (c->output) {
                bool found = false;
                for (size_t j = 0; j < i->args.len; j++) {
                    found |= label_pc(c, arg(i, j)) - c->f->name->rva == i->value;
                }
                if (!found) {
                    fail(c->c, NULL, "indirect jump does not enter an allowed label");
                }
            }
            pointer_reg(c, a);
            jump_ptr(c);
            return;
        case RET:
            return_op(c, i);
            return;
        case HALT:
            read_reg(c, a);
            exit_value(c);
            return;
        case UNREACHABLE:
            trap(c);
            return;
        default:
            fail(c->c, NULL, "unexpanded instruction");
    }
    write_reg(c, d);
}
static void check_pc(Code *c, size_t *p) {
    if (c->output && *p != c->pc) {
        fail(c->c, NULL, "inconsistent lowering size");
    }
    *p = c->pc;
}
static void function(Code *c, Name *n) {
    Function glue = {.name = n, .depth = 352};
    Function *f = c->f = n->special ? &glue : n->fn;
    check_pc(c, &n->rva);
    if (c->dump) {
        if (!n->special) {
            dump_plans(c, NULL, NONE, NONE);
        }
        Block *first = n->special ? NULL : f->blocks.data[0];
        dump_group(c, NULL, NONE, NONE, "entry", first ? first->pc : n->rva + n->size);
    }
    if (n->special) {
        if (n == c->image->start) {
            startup(c);
        } else {
            do_sys(c, "rt_sigreturn");
            trap(c);
        }
    } else if (!f->leaf) {
        parameters(c);
    }
    for (size_t j = 0; j < f->blocks.len; j++) {
        Block *b = f->blocks.data[j];
        if (!b) {
            fail(c->c, NULL, "missing block");
        }
        check_pc(c, &b->pc);
        for (size_t z = 0; z < b->ins.len; z++) {
            Ins *i = b->ins.data[z];
            check_pc(c, &i->pc);
            if (c->dump) {
                dump_plans(c, i, j, z);
                dump_group(c, i, j, z, i->op == RET ? "return" : "body",
                           i->op == SAVE ? i->resume : i->end);
            }
            if (f->leaf) {
                if (i->op == RET) {
                    bare_return(c);
                } else {
                    k(c, i->value);
                    norm(c, regtype(f, i->d)->size, false);
                }
            } else {
                body(c, i);
            }
            if (i->op == SAVE) {
                if (c->dump) {
                    dump_group(c, i, j, z, "resume", i->end);
                }
                write_reg(c, i->d);
                jump_to(c, label_pc(c, i->b));
            }
            check_pc(c, &i->end);
        }
    }
    if (c->output && n->size != c->pc - n->rva) {
        fail(c->c, NULL, "function length mismatch");
    }
    n->size = c->pc - n->rva;
}
static void dump_header(Code *c) {
    FILE *d = c->dump;
    Module *m = c->m;
    fprintf(d, "[\"dcc-lower\",1,\"%s\",\"%s\",\"lp64\",\"%016" PRIx64 "\"]\n", m->os, m->kind,
            (uint64_t)c->start);
    c->lines = 1;
    for (size_t j = 0; j < m->names.len; j++) {
        Name *n = m->names.data[j];
        if (n->size) {
            fprintf(d, "[\"sym\",%zu,\"%016" PRIx64 "\",%zu]\n", n->id, (uint64_t)n->rva, n->size);
            c->lines++;
        }
    }
    for (size_t j = 0; j < m->names.len; j++) {
        Name *n = m->names.data[j];
        if (!n->fn) {
            continue;
        }
        for (size_t z = 0; z < n->fn->blocks.len; z++) {
            Block *b = n->fn->blocks.data[z];
            fprintf(d, "[\"label\",%zu,%zu,\"%016" PRIx64 "\"]\n", n->id, z, (uint64_t)b->pc);
            c->lines++;
        }
    }
}
void lower(Code *c) {
    Image *im = c->image;
    c->pc = c->start;
    if (c->dump) {
        dump_header(c);
    }
    if (im->start) {
        function(c, im->start);
    }
    for (size_t j = 0; j < c->m->names.len; j++) {
        Name *n = c->m->names.data[j];
        if (n != im->start && (n->fn || n->special)) {
            function(c, n);
        }
    }
    if (c->dump) {
        fprintf(c->dump, "[\"end\",%zu]\n", c->lines);
    }
}
static bool frameless(Function *f) {
    if (f->params.len || f->objects.len || f->blocks.len != 1) {
        return false;
    }
    Block *b = f->blocks.data[0];
    if (!b->ins.data || !b->ins.len) {
        return false;
    }
    Ins *ret = last(&b->ins);
    if (ret->op != RET) {
        return false;
    }
    if (b->ins.len == 1) {
        return ret->a == NONE;
    }
    Ins *v = b->ins.data[0];
    return b->ins.len == 2 && v->op == CONST && v->d == ret->a && !isfp(regtype(f, v->d));
}
void build_image(Image *im) {
    Module *m = im->m;
    Context *ctx = m->c;
    im->base = im->win ? PE_IMAGE_BASE : im->biased ? 0 : ELF_EXEC_BASE;
    im->text = im->win ? PE_SECTION_ALIGNMENT : ELF_SEGMENT_ALIGNMENT;
    im->entry = im->shared ? 0 : im->text;
    im->leaf = im->win;
    for (size_t j = 0; j < m->names.len; j++) {
        Name *n = m->names.data[j];
        if (n->global) {
            for (size_t z = 0; z < n->global->fixes.len; z++) {
                push(ctx, &im->relocs, NEW(ctx, Reloc));
            }
        }
        if (n->fn) {
            normalize(ctx, n->fn);
            n->fn->leaf = im->win && frameless(n->fn);
            im->leaf &= n->fn->leaf;
            plan_function(m, n->fn);
        }
    }
    ir_check(m);
    if (im->win && im->leaf && !im->shared && (!im->main || im->crt)) {
        im->leaf = false;
    }
    if (im->win && !im->leaf) {
        if (!same(im->d->unwind, "none") || !im->d->experimental_no_unwind) {
            fail(ctx, NULL,
                 "Windows ABI unwind tables for framed functions are unavailable; experimental "
                 "output requires --unwind none --experimental-no-unwind");
        }
        fputs("dualcc: warning: experimental PE output without unwind metadata\n", stderr);
    }
    if (!im->win && same(im->d->unwind, "abi")) {
        fail(ctx, NULL, "ELF unwind generation is unavailable");
    }
    Code c = {.c = ctx, .m = m, .image = im, .start = im->text};
    lower(&c);
    im->length = c.pc - im->text;
    if (!im->length) {
        fail(ctx, NULL, "image has no executable code");
    }
    layout_data(im);
    if (im->win) {
        pe(im);
    } else {
        elf(im);
    }
    c.output = true;
    c.limit = c.pc;
    c.text = alloc_array(ctx, im->length, 1);
    const char *path = im->d->dump_lowering;
    if (path) {
        c.dump = ctx->input = open_stage(ctx, path);
        if (!c.dump) {
            io_error(ctx, path);
        }
    }
    lower(&c);
    if (path) {
        bool error = ferror(c.dump) != 0;
        ctx->input = NULL;
        if (fclose(c.dump) || error) {
            io_error(ctx, path);
        }
    }
    if (c.pc != c.limit) {
        fail(ctx, NULL, "incomplete text");
    }
    memcpy(im->file.data + im->text, c.text, im->length);
    publish(im);
}
