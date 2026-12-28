/* SPDX-License-Identifier: Apache-2.0 */
#include "dualcc/sema.h"
#include <stdlib.h>

static void require(bool test, const char *what) {
    if (!test) {
        fprintf(stderr, "failed: %s\n", what);
        exit(1);
    }
}

static void check_numbers(Context *c) {
    static const struct {
        const char *spelling;
        TypeKind kind;
        uint64_t bits;
    } cases[] = {{"0.0", TY_DOUBLE, 0},
                 {"1.0L", TY_LDOUBLE, UINT64_C(0x3ff0000000000000)},
                 {"0.1", TY_DOUBLE, UINT64_C(0x3fb999999999999a)},
                 {"0.1f", TY_FLOAT, 0x3dcccccd},
                 {"0x1p-149f", TY_FLOAT, 1},
                 {"0x1p-150f", TY_FLOAT, 0},
                 {"0x3p-150f", TY_FLOAT, 2},
                 {"1.401298464324817070923729583289916131280e-45f", TY_FLOAT, 1},
                 {"0x1.fffffep127f", TY_FLOAT, 0x7f7fffff},
                 {"0x1.fffffep-127f", TY_FLOAT, 0x800000},
                 {"1.000000059604644775390625f", TY_FLOAT, 0x3f800000},
                 {"1.000000059604644775390626f", TY_FLOAT, 0x3f800001},
                 {"1.000000178813934326171875f", TY_FLOAT, 0x3f800002},
                 {"0x1p-1074", TY_DOUBLE, 1},
                 {"0x1p-1075", TY_DOUBLE, 0},
                 {"0x3p-1075", TY_DOUBLE, 2},
                 {"4.940656458412465441765687928682213723651e-324", TY_DOUBLE, 1},
                 {"0x1.fffffffffffffp1023", TY_DOUBLE, UINT64_C(0x7fefffffffffffff)},
                 {"1.7976931348623157e308", TY_DOUBLE, UINT64_C(0x7fefffffffffffff)},
                 {"1.00000000000000011102230246251565404236316680908203125", TY_DOUBLE,
                  UINT64_C(0x3ff0000000000000)},
                 {"1.00000000000000011102230246251565404236316680908203126", TY_DOUBLE,
                  UINT64_C(0x3ff0000000000001)},
                 {"0X1.00000000000018P0L", TY_LDOUBLE, UINT64_C(0x3ff0000000000002)},
                 {"1e-99999999999999999999999", TY_DOUBLE, 0},
                 {"1e99999999999999999999999f", TY_FLOAT, 0x7f800000},
                 {"2147483648", TY_LONG, 2147483648UL},
                 {"0xffffffff", TY_UINT, UINT32_MAX},
                 {"0x8000000000000000ll", TY_ULLONG, UINT64_C(0x8000000000000000)},
                 {"01777777777777777777777uL", TY_ULONG, UINT64_MAX}};
    for (size_t i = 0; i < sizeof cases / sizeof *cases; i++) {
        Token *t = synthetic(c, (Loc){.file = "literal", .line = i + 1, .column = 1}, TK_NUM,
                             cases[i].spelling);
        Number n = number(c, t, false);
        require(n.bits == cases[i].bits && n.type->kind == cases[i].kind, t->text);
    }
}

static void long_literals(Context *c) {
    char zeros[5001];
    memset(zeros, '0', sizeof zeros - 1);
    zeros[sizeof zeros - 1] = 0;
    const char *midpoint = "1.00000000000000011102230246251565404236316680908203125";
    const char *values[] = {format(c, "1%se-5000", zeros), format(c, "0.%s1e0", zeros),
                            format(c, "%s%s", midpoint, zeros), format(c, "%s%s1", midpoint, zeros),
                            format(c, "0x1%sp-20000", zeros)};
    uint64_t one = UINT64_C(0x3ff0000000000000);
    uint64_t expected[] = {one, 0, one, one + 1, one};
    for (size_t j = 0; j < sizeof values / sizeof *values; j++) {
        Token *t = synthetic(c, (Loc){.file = "literal"}, TK_NUM, values[j]);
        require(number(c, t, false).bits == expected[j], "long literal rounding");
    }
}

static Symbol *symbol(Unit *u, const char *name) {
    for (size_t i = 0; i < u->globals.len; i++) {
        Symbol *s = u->globals.data[i];
        if (same(s->name, name)) {
            return s;
        }
    }
    fprintf(stderr, "missing symbol %s\n", name);
    exit(1);
}
static void check_pragmas(Context *c) {
    Vec tokens = preprocess(c, NULL, "tests/syntax/pragma.c");
    static const char *const names[] = {"outer", "local", "inner", "after", "last"};
    static const unsigned flags[] = {1, 0, 2, 0, 1};
    size_t seen = 0;
    for (size_t i = 0; i < tokens.len && seen < sizeof names / sizeof *names; i++) {
        Token *t = tokens.data[i];
        if (is(t, names[seen])) {
            require(t->pragmas == flags[seen], t->text);
            seen++;
        }
    }
    require(seen == sizeof names / sizeof *names, "pragma scope");
}
static void check_units_api(Context *c) {
    Unit *a = frontend(c, NULL, "tests/types/left.c");
    Unit *b = frontend(c, NULL, "tests/types/right.c");
    Vec units = {0};
    push(c, &units, a);
    push(c, &units, b);
    check_units(c, &units);
    Type *combined = symbol(a, "data")->external_type;
    require(combined == symbol(b, "data")->external_type && combined->count == 9,
            "external composite array");
}
static void check_ast(Context *c) {
    PPOptions options = {.sysroot = "."};
    Unit *u = frontend(c, &options, "tests/eval/constants.c");
    Symbol *values = symbol(u, "values");
    Constant p = symbol(u, "p")->init->constant, q = symbol(u, "q")->init->constant;
    require(p.symbol == values && p.bits == 16 && q.symbol == values && q.bits == 12,
            "relocations");
    require(symbol(u, "f")->init->constant.bits == UINT64_C(0x3fe8000000000000),
            "floating arithmetic");
    require(symbol(u, "tiny")->init->constant.bits == 1, "subnormal object");
    require(symbol(u, "neg")->init->constant.bits == (UINT64_C(1) << 63), "negative zero");
    require(symbol(u, "u")->init->constant.bits == 3, "floating cast");
    Init *h = symbol(u, "h")->init;
    require(h->children.len == 2, "sparse overridden array");
    Init *child = h->children.data[0];
    require(child->offset == 12 && child->constant.bits == 9, "overriding initializer");
    u = frontend(c, &options, "tests/types/model.c");
    for (size_t i = 0; i < u->records.len; i++) {
        Type *t = u->records.data[i];
        if (!t->tag || !same(t->tag, "B")) {
            continue;
        }
        Member *b = get(&t->fields, "b"), *d = get(&t->fields, "d");
        require(b && d && b->bit == 3 && b->width == 4 && d->offset == 8 && d->bit == 0,
                "bit-field layout");
        return;
    }
    require(false, "missing bit-field record");
}

static FILE *fixture(const char *path) {
    FILE *f = fopen(path, "wb");
    require(f != NULL, path);
    fputs("/* SPDX-License-Identifier: Apache-2.0 */\n", f);
    return f;
}
static void repeat(FILE *f, int ch, int n) {
    for (int i = 0; i < n; i++) {
        fputc(ch, f);
    }
}
static void params(FILE *f, const char *prefix) {
    for (int i = 0; i < 127; i++) {
        fprintf(f, "%s%s%d", i ? "," : "", prefix, i);
    }
}
static void limits(Context *c) {
    for (int i = 1; i <= 15; i++) {
        FILE *h = fixture(format(c, "build/level%d.h", i));
        if (i < 15) {
            fprintf(h, "#include \"level%d.h\"\n", i + 1);
        } else {
            fputs("#define DEPTH 15\n", h);
        }
        require(!fclose(h), "include write");
    }
    FILE *f = fixture("build/limits.c");
    fputs("#include \"level1.h\"\n", f);
    for (int i = 0; i < 63; i++) {
        fputs("#if 1\n", f);
    }
    for (int i = 0; i < 4095; i++) {
        fprintf(f, "#define M%d %d\n", i, i);
    }
    for (int i = 0; i < 4095; i++) {
        fprintf(f, "int global%d;\n", i);
    }
    for (int i = 0; i < 2; i++) {
        fputs("int ", f);
        repeat(f, 'g', 30);
        fprintf(f, "%d;\n", i);
        fputs("#define ", f);
        repeat(f, 'M', 62);
        fprintf(f, "%d %d\n", i, i);
    }
    fputs("int ", f);
    repeat(f, '*', 12);
    repeat(f, '(', 63);
    fputs("deep", f);
    repeat(f, ')', 63);
    fputs(";\nint object_size[16383]; char bytes[65535];\nchar line[]=\"", f);
    repeat(f, 'x', 4095);
    fputs("\";\nchar joined[]=", f);
    for (int i = 0; i < 4095; i++) {
        fputs("\"x\"\n", f);
    }
    fputs(";\nstruct Members {", f);
    for (int i = 0; i < 1023; i++) {
        fprintf(f, "int m%d;\n", i);
    }
    fputs("};\nenum Values {", f);
    for (int i = 0; i < 1023; i++) {
        fprintf(f, "V%d,\n", i);
    }
    fputs("};\n", f);
    for (int i = 0; i < 63; i++) {
        fputs("struct {", f);
    }
    fputs("int x;", f);
    for (int i = 0; i < 63; i++) {
        fputs("} member;", f);
    }
    fputs("\n#define PICK(", f);
    params(f, "a");
    fputs(") a126\nint args(", f);
    params(f, "int p");
    fputs("){return p126;}\nint call(void){return args(", f);
    params(f, "");
    fputs(") + PICK(", f);
    params(f, "");
    fputs(");}\nint stress(int n)", f);
    repeat(f, '{', 127);
    for (int i = 0; i < 511; i++) {
        fprintf(f, "int local%d;\n", i);
    }
    for (int i = 0; i < 2; i++) {
        fputs("int ", f);
        repeat(f, 'v', 62);
        fprintf(f, "%d;\n", i);
    }
    fputs("switch(n){", f);
    for (int i = 0; i < 1023; i++) {
        fprintf(f, "case %d:break;\n", i);
    }
    fputs("}return ", f);
    repeat(f, '(', 63);
    fputs("M4094+V1022+DEPTH", f);
    repeat(f, ')', 63);
    fputs(";", f);
    repeat(f, '}', 127);
    fputs("\n_Static_assert(sizeof joined==4096 && sizeof line==4096 && sizeof "
          "bytes==65535,\"limits\");\n",
          f);
    for (int i = 0; i < 63; i++) {
        fputs("#endif\n", f);
    }
    require(!fclose(f), "limits write");
}
int main(void) {
    Context *c = context_create();
    if (setjmp(c->abort)) {
        context_destroy(c);
        return 1;
    }
    check_numbers(c);
    long_literals(c);
    check_pragmas(c);
    check_units_api(c);
    check_ast(c);
    limits(c);
    context_destroy(c);
    return 0;
}
