/* SPDX-License-Identifier: Apache-2.0 */
#include "dualcc/image.h"
#include <stdlib.h>
#include <ctype.h>

static _Noreturn void usage(Context *c, const char *msg, const char *arg) {
    c->status = 2;
    fail(c, NULL, "%s: %s", msg, arg);
}
static void mode(Context *c, Driver *d, Mode m, const char *arg) {
    if (d->mode && d->mode != m) {
        usage(c, "conflicting driver mode", arg);
    }
    d->mode = m;
}
static const char *argument(Context *c, int argc, char **argv, int *index) {
    if (*index >= argc - 1) {
        usage(c, "missing argument", argv[*index]);
    }
    return argv[++*index];
}
static void pe_import(Context *c, Driver *d, const char *dll, const char *symbol) {
    if (!*dll || !*symbol || strpbrk(dll, ":\r\n\t") || strpbrk(symbol, ": \r\n\t=")) {
        usage(c, "invalid PE import", symbol);
    }
    const char *prior = get(&d->pe_imports, symbol);
    if (prior && !same(prior, dll)) {
        usage(c, "conflicting PE imports for", symbol);
    }
    set(c, &d->pe_imports, symbol, (void *)dll);
}
static bool keyword(const char *s, const char *key) {
    while (*key && toupper((unsigned char)*s) == *key) {
        key++;
        s++;
    }
    return !*key && !*s;
}
static char *def_token(Context *c, char **cursor) {
    char *s = *cursor + strspn(*cursor, " \t\r");
    bool quoted = *s == '"';
    if (quoted) {
        s++;
    }
    char *end = s + strcspn(s, quoted ? "\"" : " \t\r");
    if (quoted && !*end) {
        usage(c, "unterminated .def token", s);
    }
    if (*end) {
        *end++ = 0;
    }
    *cursor = end;
    return s;
}
static void read_def(Context *c, Driver *d, const char *path) {
    Bytes input = read_file(c, path);
    if (input.len && memchr(input.data, 0, input.len)) {
        usage(c, "NUL in .def file", path);
    }
    const char *dll = NULL;
    bool exports = false;
    char *line = finish(c, &input);
    while (*line) {
        char *cursor = line;
        line += strcspn(line, "\n");
        if (*line) {
            *line++ = 0;
        }
        cursor[strcspn(cursor, ";")] = 0;
        char *word = def_token(c, &cursor);
        if (!*word) {
            continue;
        }
        if (!dll && keyword(word, "LIBRARY")) {
            dll = def_token(c, &cursor);
            if (!*dll) {
                usage(c, "missing LIBRARY name in", path);
            }
        } else if (dll && !exports && keyword(word, "EXPORTS")) {
            exports = true;
        } else if (exports) {
            pe_import(c, d, dll, word);
            char *attr = def_token(c, &cursor);
            if (*attr == '@' && attr[1] && !attr[1 + strspn(attr + 1, "0123456789")]) {
                attr = def_token(c, &cursor);
            }
            if (*attr && !keyword(attr, "DATA")) {
                usage(c, "unsupported .def attribute", attr);
            }
        } else {
            usage(c, "expected LIBRARY and EXPORTS in", path);
        }
        if (*def_token(c, &cursor)) {
            usage(c, "unexpected .def token in", path);
        }
    }
    if (!exports) {
        usage(c, "missing EXPORTS in", path);
    }
}
Driver parse_driver(Context *c, int argc, char **argv) {
    Driver d = {.target = "linux", .kind = "auto"};
    d.pp.bundled_only = true;
    d.pp.sysroot = installation_root(c, argc ? argv[0] : "");
    bool options = true;
    for (int i = 1; i < argc; i++) {
        const char *a = argv[i];
        if (!options || *a != '-') {
            push(c, &d.inputs, argv[i]);
        } else if (same(a, "--")) {
            options = false;
        } else if (same(a, "-E")) {
            mode(c, &d, MODE_PP, a);
        } else if (same(a, "-c")) {
            mode(c, &d, MODE_COMPILE, a);
        } else if (same(a, "--check-only")) {
            mode(c, &d, MODE_CHECK, a);
        } else if (same(a, "--pie")) {
            d.pie = true;
        } else if (same(a, "--nostdlib")) {
            d.nostdlib = true;
        } else if (same(a, "--stdlib-source")) {
            d.stdlib_source = true;
        } else if (same(a, "--strict-machine")) {
            d.strict_machine = true;
        } else if (same(a, "--report")) {
            d.report = true;
        } else if (same(a, "--experimental-no-unwind")) {
            d.experimental_no_unwind = true;
        } else if (a[1] && strchr("IDUo", a[1])) {
            const char *v = a[2] ? a + 2 : argument(c, argc, argv, &i);
            if (a[1] == 'I') {
                push(c, &d.pp.dirs, (void *)v);
            } else if (a[1] == 'o') {
                d.output = v;
            } else {
                MacroOption *m = NEW(c, MacroOption);
                *m = (MacroOption){v, a[1] == 'U'};
                push(c, &d.pp.options, m);
            }
        } else if (same(a, "--pe-import")) {
            const char *v = argument(c, argc, argv, &i);
            const char *sep = strchr(v, ':');
            if (!sep) {
                usage(c, "expected DLL:SYMBOL", v);
            }
            pe_import(c, &d, slice(c, v, (size_t)(sep - v)), sep + 1);
        } else if (same(a, "--target")) {
            d.target = argument(c, argc, argv, &i);
        } else if (same(a, "--kind")) {
            d.kind = argument(c, argc, argv, &i);
        } else if (same(a, "--name")) {
            d.name = argument(c, argc, argv, &i);
        } else if (same(a, "--dump-ir")) {
            d.dump_ir = argument(c, argc, argv, &i);
        } else if (same(a, "--dump-lowering")) {
            d.dump_lowering = argument(c, argc, argv, &i);
        } else if (same(a, "--unwind")) {
            d.unwind = argument(c, argc, argv, &i);
        } else if (same(a, "--sysroot")) {
            d.pp.bundled_only = false;
            d.pp.sysroot = argument(c, argc, argv, &i);
        } else {
            usage(c, "unknown option", a);
        }
    }
    if (!same(d.target, "linux") && !same(d.target, "windows")) {
        usage(c, "invalid target", d.target);
    }
    if (!same(d.kind, "auto") && !same(d.kind, "exe") && !same(d.kind, "shared")) {
        usage(c, "invalid kind", d.kind);
    }
    if (!d.unwind) {
        d.unwind = same(d.target, "linux") ? "none" : "abi";
    }
    if (!same(d.unwind, "abi") && !same(d.unwind, "none")) {
        usage(c, "invalid unwind mode", d.unwind);
    }
    if (d.pie && (!same(d.target, "linux") || same(d.kind, "shared"))) {
        usage(c, "PIE requires Linux executable", d.kind);
    }
    if (d.pe_imports.len && (d.mode != MODE_LINK || !same(d.target, "windows"))) {
        usage(c, "PE import requires a Windows link", "--pe-import");
    }
    if (!d.inputs.len) {
        usage(c, "no input files", "expected source.c");
    }
    if (d.inputs.len > 1 && (d.mode == MODE_PP || (d.mode == MODE_COMPILE && d.output))) {
        usage(c, "expected a single input", "-E or -c -o");
    }
    if (d.mode == MODE_CHECK && d.output) {
        usage(c, "--check-only has no output", d.output);
    }
    for (size_t i = 0; i < d.inputs.len; i++) {
        const char *src = normalize_path(c, d.inputs.data[i]);
        const char *outputs[] = {d.output, d.dump_ir, d.dump_lowering};
        for (size_t j = 0; j < sizeof outputs / sizeof *outputs; j++) {
            if (outputs[j] && same(src, normalize_path(c, outputs[j]))) {
                usage(c, "output aliases input", outputs[j]);
            }
        }
    }
    return d;
}
static void compile(Context *c, Vec *contexts, int argc, char **argv) {
    Driver d = parse_driver(c, argc, argv);
    if (d.mode == MODE_PP && (d.dump_ir || d.dump_lowering || d.report)) {
        usage(c, "incompatible output request", "-E");
    }
    Vec units = {0}, modules = {0};
    for (size_t i = 0; i < d.inputs.len; i++) {
        const char *path = d.inputs.data[i];
        const char *ext = strrchr(path, '.');
        if (ext && keyword(ext, ".DEF")) {
            if (d.mode != MODE_LINK || !same(d.target, "windows")) {
                usage(c, ".def requires a Windows link", path);
            }
            read_def(c, &d, path);
            continue;
        }
        if (!d.name && d.mode == MODE_LINK) {
            d.name = stem(c, path);
        }
        if (ext && same(ext, ".dco")) {
            if (d.mode == MODE_COMPILE || d.mode == MODE_PP) {
                usage(c, "expected C source", path);
            }
            push(c, &modules, ir_read(c, read_file(c, path), d.target));
            continue;
        }
        Context *unit = context_create();
        push(c, contexts, unit);
        if (setjmp(unit->abort)) {
            c->status = unit->status;
            longjmp(c->abort, 1);
        }
        if (d.mode == MODE_PP) {
            Vec v = preprocess(unit, &d.pp, path);
            write_preprocessed(unit, d.output, &v);
        } else {
            Unit *u = frontend(unit, &d.pp, path);
            push(c, &units, u);
            if (d.mode != MODE_CHECK || d.dump_ir || same(d.target, "windows")) {
                Module *m = ir_build(c, u, d.target, false);
                ir_check(m);
                push(c, &modules, m);
            }
        }
    }
    if (d.mode != MODE_COMPILE) {
        check_units(c, &units);
    }
    if (d.mode == MODE_LINK) {
        if (!modules.len) {
            usage(c, "missing C source or object", d.inputs.data[0]);
        }
        link_units(c, &d, &modules, d.pp.sysroot);
        return;
    }
    if (d.dump_lowering || d.report || (d.dump_ir && modules.len != 1)) {
        usage(c, "incompatible output request", "non-link mode");
    }
    for (size_t i = 0; i < modules.len; i++) {
        if (d.mode == MODE_COMPILE || d.dump_ir) {
            Bytes obj = ir_dump(modules.data[i]);
            if (d.mode == MODE_COMPILE) {
                const char *path =
                    d.output ? d.output : format(c, "%s.dco", stem(c, d.inputs.data[i]));
                no_alias(c, &d, path);
                write_file(c, path, obj);
            }
            if (d.dump_ir) {
                write_file(c, d.dump_ir, obj);
            }
        }
    }
}
int run_driver(int argc, char **argv) {
    Context *c = context_create();
    Vec *contexts = NEW(c, Vec);
    if (!setjmp(c->abort)) {
        compile(c, contexts, argc, argv);
        commit_files(c);
    }
    int status = c->status;
    while (contexts->len) {
        context_destroy(pop(contexts));
    }
    context_destroy(c);
    return status;
}
