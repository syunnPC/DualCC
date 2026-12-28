/* SPDX-License-Identifier: Apache-2.0 */
#include "dualcc/source.h"
#include <stdlib.h>
#include <errno.h>
Loc source_loc(const Source *s, const char *p) {
    Position pos = s->positions[p - s->text];
    return (Loc){s->path, pos.line, pos.column, s->include, NULL, NULL};
}

Source *source_text(Context *c, const char *path, const char *text, const Loc *include) {
    Source *s = NEW(c, Source);
    size_t n = add_size(c, strlen(text), 1);
    char *out = alloc_array(c, add_size(c, n, 4), 1);
    *s = (Source){path, out, alloc_array(c, n, sizeof(Position)), include};
    const char *p = text;
    if (strncmp(p, "\xef\xbb\xbf", 3) == 0) {
        p += 3;
    }
    size_t line = 1, col = 1, k = 0;
    bool splice = false;
    while (*p) {
        const char *start = p;
        Position pos = {line, col};
        unsigned char ch = (unsigned char)*p++;
        const char *tri = "=/'()!<>-";
        const char *hit;
        if (ch == '?' && *p == '?' && p[1] && (hit = strchr(tri, p[1]))) {
            ch = (unsigned char)"#\\^[]|{}~"[hit - tri];
            p += 2;
            col += 2;
        }
        if (ch == '\r') {
            if (*p == '\n') {
                p++;
            }
            ch = '\n';
        }
        if (ch == '\n') {
            line++;
            col = 1;
            if (splice) {
                k--;
                splice = false;
                continue;
            }
        } else {
            col++;
        }
        splice = ch == '\\';
        if (ch >= 128) {
            Loc loc = {.file = path, .line = pos.line, .column = pos.column, .include = include};
            p = start;
            utf_read(c, &loc, &p);
            while (start < p) {
                s->positions[k] = pos;
                out[k++] = *start++;
            }
        } else {
            s->positions[k] = pos;
            out[k++] = (char)ch;
        }
    }
    s->positions[k] = (Position){line, col};
    return s;
}
Source *source_read(Context *c, const char *path, const Loc *include) {
    FILE *f = fopen(path, "rb");
    if (!f) {
        return NULL;
    }
    c->input = f;
    Bytes b = {0};
    unsigned char buf[8192];
    size_t n;
    while ((n = fread(buf, 1, sizeof buf, f))) {
        if (memchr(buf, 0, n)) {
            fail(c, include, "NUL byte in '%s'", path);
        }
        put_bytes(c, &b, buf, n);
    }
    bool error = ferror(f) != 0;
    c->input = NULL;
    if (fclose(f) || error) {
        io_error(c, path);
    }
    return source_text(c, path, finish(c, &b), include);
}
static const char *current_directory(Context *c) {
    for (size_t n = 256;; n = mul_size(c, n, 2)) {
        char *buf = alloc_array(c, n, 1);
        char *cwd = host_getcwd(buf, n);
        if (cwd) {
            return cwd;
        }
        if (errno != ERANGE) {
            io_error(c, "getcwd");
        }
    }
}
const char *normalize_path(Context *c, const char *path) {
    if (*path != '/') {
        path = format(c, "%s/%s", current_directory(c), path);
    }
    Vec parts = {0};
    for (const char *q = path; *q;) {
        if (*q == '/') {
            q++;
            continue;
        }
        const char *end = strchr(q, '/');
        if (!end) {
            end = q + strlen(q);
        }
        const char *part = slice(c, q, (size_t)(end - q));
        q = end;
        if (same(part, ".") || (same(part, "..") && !parts.len && *path == '/')) {
            continue;
        }
        if (same(part, "..") && parts.len && !same(last(&parts), "..")) {
            pop(&parts);
        } else {
            push(c, &parts, (void *)part);
        }
    }
    Bytes b = {0};
    if (*path == '/') {
        put_le(c, &b, '/', 1);
    }
    for (size_t i = 0; i < parts.len; i++) {
        const char *part = parts.data[i];
        put_bytes(c, &b, part, strlen(part));
        put_le(c, &b, '/', 1);
    }
    return finish(c, &b);
}
