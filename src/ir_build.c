/* SPDX-License-Identifier: Apache-2.0 */
#include "dualcc/ir.h"

typedef struct {
    Context *c;
    Module *m;
    Function *f;
    Block *block;
    Map layouts;
} Build;

static IRType *type_of(Build *b, Type *t) {
    if (t->kind == TY_VOID) {
        return NULL;
    }
    if (floating(t)) {
        return t->size == 4 ? f32 : f64;
    }
    if (t->kind == TY_PTR || t->kind == TY_FUNC) {
        return ptr;
    }
    if (integer(t)) {
        return t->size == 1 ? i8 : t->size == 2 ? i16 : t->size == 4 ? i32 : i64;
    }
    Context *c = b->c;
    const char *key = format(c, "%p", (void *)canonical(t));
    IRType *r = get(&b->layouts, key);
    if (r) {
        return r;
    }
    if (!complete(t)) {
        fail(c, NULL, "incomplete by-value type");
    }
    r = NEW(c, IRType);
    *r = (IRType){
        .code = t->kind == TY_UNION ? "union" : "struct", .size = t->size, .align = t->align};
    for (size_t j = 0; j < (record(t) ? t->members.len : t->count); j++) {
        Member *m = record(t) ? t->members.data[j] : NULL;
        if (m && ((m->bitfield && !m->width) || !complete(m->type))) {
            continue;
        }
        Field *v = NEW(c, Field);
        v->type = type_of(b, m ? m->type : t->base);
        v->offset = m ? m->offset : j * t->base->size;
        if (m && m->bitfield) {
            v->bit = m->bit;
            v->width = m->width;
        }
        push(c, &r->fields, v);
    }
    r->id = b->m->layouts.len;
    push(c, &b->m->layouts, r);
    set(c, &b->layouts, key, r);
    return r;
}
static Type *promoted(Build *b, Type *t) {
    return t->kind == TY_FLOAT ? primitive(b->c, TY_DOUBLE) : integer(t) ? promote(b->c, t) : t;
}
static Sig *signature(Build *b, Type *t, Vec *args) {
    Sig *s = ir_sig(b->m, type_of(b, t->base));
    s->variadic = t->variadic || (!t->prototype && !t->old_style);
    s->fixed = t->params.len;
    for (size_t i = 0; i < (args ? args->len : t->params.len); i++) {
        Type *a = args ? ((Ast *)args->data[i])->type : ((Symbol *)t->params.data[i])->type;
        push(b->c, &s->params, type_of(b, t->old_style ? promoted(b, a) : a));
    }
    return s;
}
static size_t object(Build *b, Type *type, size_t align) {
    Object *o = NEW(b->c, Object);
    o->size = type->size;
    o->align = align > type->align ? align : type->align;
    push(b->c, &b->f->objects, o);
    return b->f->objects.len - 1;
}
static size_t reg(Build *b, IRType *t) {
    if (!t) {
        return NONE;
    }
    push(b->c, &b->f->regs, isobj(t) ? ptr : t);
    return b->f->regs.len - 1;
}
static size_t block(Build *b) {
    Block *v = NEW(b->c, Block);
    v->id = b->f->blocks.len;
    push(b->c, &b->f->blocks, v);
    return v->id;
}
static bool closed(Build *b) {
    Ins *i = last(&b->block->ins);
    return i && i->op >= SAVE;
}
static void select_block(Build *b, size_t id) {
    b->block = b->f->blocks.data[id];
}
static Ins *emit(Build *b, Op op, size_t d, size_t a, size_t v) {
    if (closed(b)) {
        select_block(b, block(b));
    }
    Ins *i = NEW(b->c, Ins);
    *i = (Ins){.op = op, .d = d, .a = a, .b = v};
    push(b->c, &b->block->ins, i);
    return i;
}
static void jump(Build *b, size_t id) {
    if (!closed(b)) {
        emit(b, GOTO, NONE, id, NONE);
    }
}
static void enter_block(Build *b, size_t id) {
    jump(b, id);
    select_block(b, id);
}
static void branch(Build *b, size_t a, size_t yes, size_t no) {
    emit(b, IF, no, a, yes);
}
static size_t operation(Build *b, Op op, const char *sub, IRType *type, size_t a, size_t v) {
    size_t d = reg(b, type);
    emit(b, op, d, a, v)->sub = sub;
    return d;
}
static size_t constant(Build *b, IRType *t, uint64_t value) {
    size_t d = reg(b, t);
    emit(b, CONST, d, NONE, NONE)->value = value & (UINT64_MAX >> (64 - t->size * 8));
    return d;
}
static size_t imm(Build *b, const char *op, size_t a, uint64_t k) {
    IRType *t = regtype(b->f, a);
    return operation(b, BIN, op, t, a, constant(b, t, k));
}
static size_t address(Build *b, Name *name, size_t obj, size_t off) {
    size_t d = reg(b, ptr);
    Ins *i = emit(b, name ? SYMBOL : LOCAL, d, obj, NONE);
    i->name = name;
    i->value = off;
    return d;
}
static size_t temp(Build *b, Type *t) {
    return address(b, NULL, object(b, t, 0), 0);
}
static size_t offset(Build *b, size_t p, size_t off) {
    return operation(b, OFFSET, NULL, ptr, p, constant(b, i64, off));
}
static size_t truth(Build *b, size_t r, bool invert) {
    IRType *t = regtype(b->f, r);
    return operation(b, isfp(t) ? FCMP : ICMP, invert ? "eq" : "ne", i32, r, constant(b, t, 0));
}
static size_t cast(Build *b, size_t r, IRType *t, bool sign) {
    IRType *s = regtype(b->f, r);
    if (s == t) {
        return r;
    }
    const char *op;
    if (s == ptr) {
        op = "ptrtoint";
    } else if (t == ptr) {
        if (s->size < 8) {
            r = cast(b, r, i64, sign);
        }
        op = "inttoptr";
    } else if (isfp(s) && isfp(t)) {
        op = "fwidth";
    } else if (isfp(s)) {
        op = sign ? "ftosi" : "ftoui";
        if (t->size < 4) {
            return cast(b, cast(b, r, i32, sign), t, sign);
        }
    } else if (isfp(t)) {
        op = sign ? "sitof" : "uitof";
        if (s->size < 4) {
            r = cast(b, r, i32, sign);
        }
    } else {
        op = t->size < s->size ? "trunc" : sign ? "sext" : "zext";
    }
    return operation(b, CAST, op, t, r, NONE);
}
static size_t convert_value(Build *b, size_t r, Type *s, Type *t) {
    if (t->kind == TY_VOID) {
        return NONE;
    }
    if (record(t)) {
        return r;
    }
    if (t->kind == TY_BOOL) {
        return cast(b, truth(b, r, false), i8, false);
    }
    return cast(b, r, type_of(b, t), floating(s) ? !t->unsign : !s->unsign);
}
static size_t expr(Build *b, Ast *a);
static void initialize(Build *b, size_t p, Init *init, bool root);
static size_t lvalue(Build *b, Ast *a) {
    switch (a->kind) {
        case AST_NAME:
            return address(b, a->symbol->binding, a->symbol->object, 0);
        case AST_MEMBER:
            return offset(b, a->left->lvalue ? lvalue(b, a->left) : expr(b, a->left),
                          a->member->offset);
        case AST_UNARY:
            return expr(b, a->left);
        case AST_COMPOUND:
            if (!a->static_duration) {
                size_t p = temp(b, a->type);
                initialize(b, p, a->init, true);
                return p;
            }
            break;
        case AST_STRING:
            break;
        default:
            fail(b->c, &a->token->loc, "invalid object address");
    }
    return address(b, a->binding, NONE, 0);
}
static uint64_t mask(size_t width) {
    return UINT64_MAX >> (64 - width);
}
static size_t extract(Build *b, size_t v, Member *m, bool sign) {
    size_t bits = m->type->size * 8;
    if (bits == m->width) {
        return v;
    }
    v = imm(b, "shl", v, bits - m->width - m->bit);
    return imm(b, sign ? "ashr" : "lshr", v, bits - m->width);
}
static size_t read_value(Build *b, size_t p, Type *t, Member *m, size_t *raw) {
    if (record(t) || t->kind == TY_ARRAY) {
        return p;
    }
    size_t v = reg(b, type_of(b, t));
    Ins *i = emit(b, LOAD, v, p, t->align);
    i->value = !!(t->qual & Q_VOLATILE);
    if (raw) {
        *raw = v;
    }
    return m && m->bitfield ? extract(b, v, m, !t->unsign) : v;
}
static size_t write_value(Build *b, size_t p, size_t v, Type *t, Member *m, size_t raw) {
    if (record(t) || t->kind == TY_ARRAY) {
        emit(b, COPY, p, v, constant(b, i64, t->size));
        return p;
    }
    size_t result = v;
    if (m && m->bitfield) {
        if (raw == NONE) {
            raw = read_value(b, p, t, NULL, NULL);
        }
        uint64_t field = mask(m->width) << m->bit;
        size_t old = imm(b, "and", raw, ~field);
        v = imm(b, "shl", v, m->bit);
        v = imm(b, "and", v, field);
        result = extract(b, v, m, !t->unsign);
        v = operation(b, BIN, "or", type_of(b, t), old, v);
    }
    emit(b, STORE, NONE, p, v)->value = (t->align << 1) | !!(t->qual & Q_VOLATILE);
    return result;
}
static void initialize(Build *b, size_t p, Init *init, bool root) {
    Type *t = init->type;
    if (root && (record(t) || t->kind == TY_ARRAY) && (!init->value || t->kind == TY_ARRAY)) {
        size_t zero = constant(b, i8, 0);
        emit(b, FILL, p, zero, constant(b, i64, t->size));
    }
    if (init->value) {
        size_t q = offset(b, p, init->offset);
        size_t v = expr(b, init->value);
        if (t->kind == TY_ARRAY) {
            size_t n = init->value->bytes.len;
            emit(b, COPY, q, v, constant(b, i64, n < t->size ? n : t->size));
        } else {
            write_value(b, q, v, t, init->member, NONE);
        }
    }
    for (size_t j = 0; j < init->children.len; j++) {
        initialize(b, p, init->children.data[j], false);
    }
}
static size_t binary(Build *b, const char *op, size_t x, size_t y, Type *t, Type *u) {
    if ((same(op, "+") || same(op, "-")) && (t->kind == TY_PTR || u->kind == TY_PTR)) {
        if (t->kind == TY_PTR && u->kind == TY_PTR) {
            size_t l = cast(b, x, i64, false), r = cast(b, y, i64, false);
            return imm(b, "sdiv", operation(b, BIN, "sub", i64, l, r), t->base->size);
        }
        if (t->kind != TY_PTR) {
            size_t tmp = x;
            x = y;
            y = tmp;
            t = u;
        }
        y = imm(b, "mul", y, t->base->size);
        if (same(op, "-")) {
            y = operation(b, UN, "neg", i64, y, NONE);
        }
        return operation(b, OFFSET, NULL, ptr, x, y);
    }
    static const char *const ops[][4] = {
        {"+", "add", "add", "add"},   {"-", "sub", "sub", "sub"},  {"*", "mul", "mul", "mul"},
        {"/", "sdiv", "udiv", "div"}, {"%", "srem", "urem", NULL}, {"&", "and", "and", NULL},
        {"|", "or", "or", NULL},      {"^", "xor", "xor", NULL},   {"<<", "shl", "shl", NULL},
        {">>", "ashr", "lshr", NULL}, {"==", "eq", "eq", "eq"},    {"!=", "ne", "ne", "ne"},
        {"<", "slt", "ult", "lt"},    {"<=", "sle", "ule", "le"},  {">", "sgt", "ugt", "gt"},
        {">=", "sge", "uge", "ge"}};
    for (size_t i = 0; i < sizeof ops / sizeof *ops; i++) {
        if (same(op, ops[i][0])) {
            bool fp = floating(t), cmp = i >= 10;
            return operation(b, cmp ? (fp ? FCMP : ICMP) : (fp ? FBIN : BIN),
                             ops[i][fp          ? 3
                                    : t->unsign ? 2
                                                : 1],
                             cmp ? i32 : type_of(b, t), x, y);
        }
    }
    fail(b->c, NULL, "unknown operator %s", op);
}
static size_t test(Build *b, Ast *a) {
    size_t r = expr(b, a);
    return floating(a->type) ? truth(b, r, false) : r;
}
static size_t choice(Build *b, Ast *a) {
    bool cond = a->kind == AST_COND, or_op = !cond && same(a->op, "||");
    size_t d = reg(b, type_of(b, a->type)), yes = block(b), no = block(b), end = block(b);
    branch(b, test(b, a->left), yes, no);
    for (size_t j = 0; j < 2; j++) {
        select_block(b, j ? no : yes);
        size_t r;
        if (cond) {
            r = expr(b, j ? a->third : a->right);
        } else if ((j == 0) == or_op) {
            r = constant(b, i32, or_op);
        } else {
            r = truth(b, expr(b, a->right), false);
        }
        if (d != NONE) {
            emit(b, MOV, d, r, NONE);
        }
        jump(b, end);
    }
    select_block(b, end);
    return d;
}
static size_t call(Build *b, Ast *a) {
    Ast *target = a->left;
    Name *name = target->kind == AST_DECAY && target->left->kind == AST_NAME &&
                         target->left->type->kind == TY_FUNC
                     ? target->left->symbol->binding
                     : NULL;
    size_t callee = name ? NONE : expr(b, target);
    Sig *s = signature(b, target->type->base, &a->items);
    Vec args = {0};
    for (size_t j = 0; j < a->items.len; j++) {
        Ast *x = a->items.data[j];
        size_t r = expr(b, x);
        if (record(x->type)) {
            size_t p = address(b, NULL, object(b, x->type, 16), 0);
            write_value(b, p, r, x->type, NULL, NONE);
            r = p;
        }
        push(b->c, &args, index_new(b->c, r));
    }
    size_t d = record(a->type) ? temp(b, a->type) : reg(b, s->result);
    Ins *i = emit(b, name ? CALL : ICALL, d, callee, NONE);
    i->sig = s;
    i->name = name;
    i->args = args;
    return d;
}
static size_t intrinsic(Build *b, Ast *a) {
    const char *s = a->op;
    size_t x = expr(b, a->left), y = expr(b, a->right);
    IRType *t = type_of(b, a->type);
    size_t d = record(a->type) ? temp(b, a->type) : reg(b, t);
    if (same(s, "va_start")) {
        emit(b, VASTART, NONE, x, NONE);
    } else if (same(s, "va_arg")) {
        emit(b, VAARG, d, x, NONE)->type = t;
    } else if (same(s, "va_end")) {
        emit(b, VAEND, NONE, x, NONE);
    } else if (same(s, "va_copy")) {
        emit(b, VACOPY, NONE, x, y);
    } else if (same(s, "fenv")) {
        static const char *const ops[] = {"readControl", "readFlags", "writeControl", "writeFlags"};
        emit(b, ENV, d, x, NONE)->sub = ops[a->bits];
    } else if (same(s, "setjmp")) {
        size_t l = block(b);
        emit(b, SAVE, d, x, l);
        select_block(b, l);
    } else if (same(s, "longjmp")) {
        emit(b, RESTORE, NONE, x, y);
    } else if (same(s, "syscall")) {
        Vec args = {0};
        for (size_t j = 0; j < a->items.len; j++) {
            push(b->c, &args, index_new(b->c, expr(b, a->items.data[j])));
        }
        Ins *i = emit(b, SYS, d, NONE, NONE);
        i->value = a->bits;
        i->args = args;
    } else {
        emit(b, same(s, "halt") ? HALT : UNREACHABLE, NONE, x, NONE);
    }
    return d;
}
static size_t assignment(Build *b, Ast *a) {
    Ast *l = a->left, *r = a->right;
    Type *t = a->type;
    const char *op = a->op;
    size_t p = lvalue(b, l), raw = NONE;
    if (!a->compute) {
        return write_value(b, p, expr(b, r), l->type, l->member, NONE);
    }
    Type *u = a->compute;
    size_t old = read_value(b, p, l->type, l->member, &raw);
    size_t x = convert_value(b, old, l->type, u), y;
    if (r) {
        y = expr(b, r);
    } else {
        y = constant(b, i32, 1);
        y = convert_value(b, y, primitive(b->c, TY_INT),
                          u->kind == TY_PTR ? primitive(b->c, TY_LONG) : u);
    }
    size_t v =
        binary(b, slice(b->c, op, strlen(op) - 1), x, y, u, r ? r->type : primitive(b->c, TY_LONG));
    v = write_value(b, p, convert_value(b, v, u, t), l->type, l->member, raw);
    return a->postfix ? old : v;
}
static size_t binary_expr(Build *b, Ast *a) {
    Ast *l = a->left, *r = a->right;
    Type *t = a->type;
    const char *op = a->op;
    /* A literal NaN is quiet. Finite arithmetic must still use the
       execution-time rounding mode, even for literal operands. */
    if (floating(t) && l->kind == AST_NUMBER && r->kind == AST_NUMBER && !same(op, ",")) {
        uint64_t v = fp_binary(b->c, op, (Number){l->type, l->bits}, (Number){r->type, r->bits},
                               &a->token->loc);
        uint64_t inf = t->size == 4 ? UINT64_C(0x7f800000) : UINT64_C(0x7ff0000000000000);
        if ((v & (UINT64_MAX >> (65 - t->size * 8))) > inf) {
            return constant(b, type_of(b, t), v);
        }
    }
    if (same(op, "&&") || same(op, "||")) {
        return choice(b, a);
    }
    size_t x = expr(b, l), y = expr(b, r);
    return same(op, ",") ? y : binary(b, op, x, y, l->type, r->type);
}
static size_t expr(Build *b, Ast *a) {
    if (!a) {
        return NONE;
    }
    Ast *l = a->left;
    Type *t = a->type;
    const char *op = a->op;
    switch (a->kind) {
        case AST_NUMBER:
            return constant(b, type_of(b, t), a->bits);
        case AST_STRING:
        case AST_NAME:
        case AST_COMPOUND:
            return lvalue(b, a);
        case AST_MEMBER:
        case AST_LOAD: {
            Ast *v = a->kind == AST_LOAD ? l : a;
            return read_value(b, lvalue(b, v), v->type, v->member, NULL);
        }
        case AST_DECAY:
            return lvalue(b, l);
        case AST_CAST:
            return convert_value(b, expr(b, l), l->type, t);
        case AST_CALL:
            return call(b, a);
        case AST_INTRINSIC:
            return intrinsic(b, a);
        case AST_UNARY: {
            if (same(op, "&")) {
                return lvalue(b, l);
            }
            size_t x = expr(b, l);
            if (same(op, "+") || same(op, "*")) {
                return x;
            }
            if (same(op, "!")) {
                return truth(b, x, true);
            }
            return operation(b, UN,
                             same(op, "~") ? "not"
                             : floating(t) ? "fneg"
                                           : "neg",
                             type_of(b, t), x, NONE);
        }
        case AST_COND:
            return choice(b, a);
        case AST_BINARY:
            return binary_expr(b, a);
        case AST_UPDATE:
        case AST_ASSIGN:
            return assignment(b, a);
        default:
            fail(b->c, &a->token->loc, "expected expression");
    }
}
static size_t label(Build *b, Ast *a) {
    if (!a->label) {
        a->label = block(b);
    }
    return a->label;
}
static void stmt(Build *b, Ast *a);
static void loop_stmt(Build *b, Ast *a) {
    bool loop = a->kind == AST_FOR;
    Ast *cond = loop ? a->right : a->left;
    if (loop) {
        stmt(b, a->left);
    }
    size_t check = block(b), body = block(b), end = label(b, a);
    a->next = loop ? block(b) : check;
    jump(b, a->kind == AST_DO ? body : check);
    select_block(b, check);
    if (cond) {
        branch(b, test(b, cond), body, end);
    } else {
        jump(b, body);
    }
    select_block(b, body);
    stmt(b, a->body);
    jump(b, a->next);
    if (loop) {
        select_block(b, a->next);
        expr(b, a->third);
        jump(b, check);
    }
    select_block(b, end);
}
static void switch_stmt(Build *b, Ast *a) {
    size_t r = expr(b, a->left);
    Ins *i = emit(b, SWITCH, NONE, r, label(b, a));
    for (size_t j = 0; j < a->items.len; j++) {
        Ast *x = a->items.data[j];
        size_t l = label(b, x);
        if (x->left) {
            Edge *e = NEW(b->c, Edge);
            *e = (Edge){x->bits, l};
            push(b->c, &i->args, e);
        } else {
            i->b = l;
        }
    }
    stmt(b, a->body);
    enter_block(b, a->label);
}
static void stmt(Build *b, Ast *a) {
    if (!a) {
        return;
    }
    switch (a->kind) {
        case AST_BLOCK:
            for (size_t j = 0; j < a->items.len; j++) {
                stmt(b, a->items.data[j]);
            }
            break;
        case AST_DECL:
            if (!a->symbol->static_duration && a->symbol->init) {
                initialize(b, address(b, NULL, a->symbol->object, 0), a->symbol->init, true);
            }
            break;
        case AST_EXPR:
            expr(b, a->left);
            break;
        case AST_LABEL:
        case AST_CASE:
            enter_block(b, label(b, a));
            stmt(b, a->body);
            break;
        case AST_GOTO:
        case AST_BREAK:
            jump(b, label(b, a->target));
            break;
        case AST_CONTINUE:
            jump(b, a->target->next);
            break;
        case AST_RETURN: {
            size_t r = expr(b, a->left);
            emit(b, RET, NONE, r, NONE);
            break;
        }
        case AST_IF: {
            size_t yes = block(b), no = block(b), end = block(b);
            branch(b, test(b, a->left), yes, no);
            select_block(b, yes);
            stmt(b, a->body);
            jump(b, end);
            select_block(b, no);
            stmt(b, a->right);
            enter_block(b, end);
            break;
        }
        case AST_SWITCH:
            switch_stmt(b, a);
            break;
        case AST_FOR:
        case AST_DO:
        case AST_WHILE:
            loop_stmt(b, a);
            break;
        default:
            expr(b, a);
    }
}
static void function(Build *b, Symbol *s) {
    Name *n = s->binding;
    Function *f = NEW(b->c, Function);
    n->fn = b->f = f;
    f->name = n;
    select_block(b, block(b));
    for (size_t j = 0; j < s->params.len; j++) {
        Symbol *p = s->params.data[j];
        p->object = object(b, p->type, p->align);
        Binding *v = NEW(b->c, Binding);
        v->object = record(p->type);
        v->id = v->object ? p->object : reg(b, n->sig->params.data[j]);
        push(b->c, &f->params, v);
    }
    for (size_t j = 0; j < s->locals.len; j++) {
        Symbol *p = s->locals.data[j];
        if (!p->static_duration) {
            p->object = object(b, p->type, p->align);
        }
    }
    for (size_t j = 0; j < s->params.len; j++) {
        Symbol *p = s->params.data[j];
        Binding *v = f->params.data[j];
        if (!v->object) {
            size_t addr = address(b, NULL, p->object, 0), x = v->id;
            if (regtype(f, x) != type_of(b, p->type)) {
                x = convert_value(b, x, promoted(b, p->type), p->type);
            }
            write_value(b, addr, x, p->type, NULL, NONE);
        }
    }
    stmt(b, s->body);
    if (!closed(b)) {
        if (!n->sig->result) {
            emit(b, RET, NONE, NONE, NONE);
        } else if (same(s->name, "main") && n->sig->result == i32) {
            emit(b, RET, NONE, constant(b, i32, 0), NONE);
        } else {
            emit(b, UNREACHABLE, NONE, NONE, NONE);
        }
    }
}
static void static_scalar(Build *b, Global *g, Init *init, size_t k) {
    Constant c = init->constant;
    size_t w = init->type->size;
    if (!scalar(init->type) || w > sizeof c.bits) {
        fail(b->c, &init->value->token->loc, "expected scalar constant");
    }
    if (c.symbol || c.literal) {
        Fix *fix = NEW(b->c, Fix);
        *fix = (Fix){k, c.symbol ? c.symbol->binding : c.literal->binding, c.bits};
        push(b->c, &g->fixes, fix);
        return;
    }
    uint64_t v = c.bits;
    Member *m = init->member;
    if (m && m->bitfield) {
        uint64_t old = 0;
        for (size_t j = 0; j < w; j++) {
            old |= (uint64_t)g->init.data[k + j] << (j * 8);
        }
        v = (old & ~(mask(m->width) << m->bit)) | ((v & mask(m->width)) << m->bit);
    }
    for (size_t j = 0; j < w; j++) {
        g->init.data[k + j] = (unsigned char)(v >> (j * 8));
    }
}
static void static_init(Build *b, Global *g, Init *init, size_t base) {
    size_t k = add_size(b->c, base, init->offset), w = init->type->size;
    if (k > g->size || w > g->size - k) {
        fail(b->c, NULL, "invalid initializer range");
    }
    Ast *a = init->value;
    if (a) {
        if (a->kind == AST_STRING) {
            memcpy(g->init.data + k, a->bytes.data, a->bytes.len < w ? a->bytes.len : w);
        } else if (a->kind == AST_COMPOUND) {
            static_init(b, g, a->init, k);
        } else {
            static_scalar(b, g, init, k);
        }
    }
    for (size_t j = 0; j < init->children.len; j++) {
        static_init(b, g, init->children.data[j], base);
    }
}
static void global(Build *b, Name *n, Type *t, size_t align, Init *init, Bytes *str) {
    Global *g = n->global = NEW(b->c, Global);
    g->size = t->size;
    g->align = align ? align : t->align;
    g->section = "bss";
    n->data = true;
    if (str || init) {
        g->section = str || (t->qual & Q_CONST) ? "r" : "rw";
        g->init.len = g->size;
        g->init.data = alloc_array(b->c, g->size, 1);
        if (str) {
            memcpy(g->init.data, str->data, g->size);
        } else {
            static_init(b, g, init, 0);
        }
        if (g->fixes.len) {
            g->section = "rw";
        }
    }
}
static Name *local(Build *b, const char *s) {
    return ir_name(b->m, format(b->c, ".%zu.%s", b->m->names.len, s));
}
static const char *model(Context *c, Type *t);
static const char *nested_model(Context *c, Type *t) {
    const char *s = model(c, t);
    return t->qual ? format(c, "q%u.%s", t->qual, s) : s;
}
static const char *model(Context *c, Type *t) {
    if (t->kind == TY_PTR) {
        return format(c, "p%s", nested_model(c, t->base));
    }
    if (t->kind == TY_ARRAY) {
        return format(c, "a%zu.%s", t->count, nested_model(c, t->base));
    }
    if (record(t)) {
        return format(c, "%d.%s", t->kind, t->tag ? t->tag : "");
    }
    if (t->kind == TY_FUNC) {
        const char *s = format(c, "f%s", nested_model(c, t->base));
        if (!t->prototype) {
            return format(c, "%s?", s);
        }
        for (size_t j = 0; j < t->params.len; j++) {
            Symbol *p = t->params.data[j];
            s = format(c, "%s,%s", s, model(c, p->type));
        }
        return format(c, "%s%s", s, t->variadic ? "..." : ")");
    }
    return format(c, "%d", t->kind);
}
static void bind_symbols(Build *b, Unit *u, bool helper) {
    Module *m = b->m;
    Context *c = b->c;
    for (size_t j = 0; j < u->globals.len; j++) {
        Symbol *s = u->globals.data[j];
        const char *key = s->name;
        if (helper && s->linkage == LINK_EXTERNAL) {
            char *v = slice(c, key, strlen(key));
            for (size_t h = 0; v[h]; h++) {
                if (v[h] == '_') {
                    v[h] = '.';
                }
            }
            key = v;
        }
        Name *n = s->binding = s->linkage == LINK_EXTERNAL ? ir_name(m, key) : local(b, key);
        n->tls = s->thread_local;
        n->tentative = s->tentative;
        n->data = s->type->kind != TY_FUNC;
        if (!helper && s->linkage == LINK_EXTERNAL) {
            n->model = model(c, s->type);
            if (n->data && record(s->type) && complete(s->type)) {
                const char *shape =
                    format(c, "%s.%zu.%zu", n->model, s->type->size, s->type->align);
                for (size_t idx = 0; idx < s->type->members.len; idx++) {
                    Member *v = s->type->members.data[idx];
                    shape = format(c, "%s;%s,%s,%zu,%u,%u", shape, v->name ? v->name : "",
                                   model(c, v->type), v->offset, v->bit, v->width);
                }
                n->model = shape;
            }
        }
        if (!n->data) {
            n->sig = signature(b, s->type, NULL);
            for (size_t k = 0; k < s->locals.len; k++) {
                Symbol *x = s->locals.data[k];
                if (x->static_duration) {
                    x->binding = local(b, x->name);
                }
            }
        }
    }
}
Module *ir_build(Context *c, Unit *u, const char *os, bool helper) {
    Module *m = new_module(c, os);
    Build b = {.c = c, .m = m};
    bind_symbols(&b, u, helper);
    for (size_t j = 0; j < u->literals.len; j++) {
        Ast *a = u->literals.data[j];
        a->binding = local(&b, "literal");
    }
    for (size_t j = 0; j < u->literals.len; j++) {
        Ast *a = u->literals.data[j];
        global(&b, a->binding, a->type, 0, a->init, a->kind == AST_STRING ? &a->bytes : NULL);
    }
    for (size_t j = 0; j < u->globals.len; j++) {
        Symbol *s = u->globals.data[j];
        Name *n = s->binding;
        if (!s->defined || s->inline_only) {
            if (!n->sig) {
                n->sig = ir_sig(m, NULL);
            }
            n->contract = ir_name(m, n->data ? "C.data" : "C.function");
        } else if (s->body) {
            for (size_t k = 0; k < s->locals.len; k++) {
                Symbol *x = s->locals.data[k];
                if (x->static_duration) {
                    global(&b, x->binding, x->type, x->align, x->init, NULL);
                }
            }
            function(&b, s);
        } else {
            global(&b, n, s->type, s->align, s->init, NULL);
        }
    }
    if (!helper) {
        for (size_t j = 0; j < m->names.len; j++) {
            Name *n = m->names.data[j];
            if (n->model || n->tls) {
                ir_name(m, format(c, ".C.%zu.%d%d.%s", j, n->tentative, n->tls,
                                  n->model ? n->model : ""));
            }
        }
    }
    return m;
}
