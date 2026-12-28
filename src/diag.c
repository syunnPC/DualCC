/* SPDX-License-Identifier: Apache-2.0 */
#include "dualcc/base.h"
#include <stdarg.h>
#include <errno.h>
static void location(const Loc *at) {
    fprintf(stderr, "%s:%zu:%zu: ", at->file, at->line, at->column);
}
_Noreturn void fail(Context *c, const Loc *at, const char *fmt, ...) {
    if (at) {
        location(at);
    } else {
        fputs("dualcc: ", stderr);
    }
    fputs("error: ", stderr);
    va_list ap;
    va_start(ap, fmt);
    vfprintf(stderr, fmt, ap);
    va_end(ap);
    fputc('\n', stderr);
    for (const Loc *p = at; p; p = p->expansion) {
        if (p->expansion) {
            location(p->expansion);
            fprintf(stderr, "note: expanded from macro '%s'\n", p->macro);
        }
        for (const Loc *q = p->include; q; q = q->include) {
            location(q);
            fputs("note: included from here\n", stderr);
        }
    }
    if (!c->status) {
        c->status = 1;
    }
    longjmp(c->abort, 1);
}
_Noreturn void io_error(Context *c, const char *path) {
    c->status = 2;
    fail(c, NULL, "%s: %s", path, strerror(errno));
}
