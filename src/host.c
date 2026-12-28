/* SPDX-License-Identifier: Apache-2.0 */
#define _POSIX_C_SOURCE 200809L
#include "dualcc/image.h"
#include <stdlib.h>
#include <errno.h>
#ifndef __DUALCC__
#include <sys/stat.h>
#include <unistd.h>
#endif

const char *installation_root(Context *c, const char *program) {
    const char *slash = strrchr(program, '/');
    if (!slash) {
        const char *path = getenv("PATH");
        while (*program && path) {
            const char *end = strchr(path, ':');
            size_t len = end ? (size_t)(end - path) : strlen(path);
            const char *dir = len ? slice(c, path, len) : ".";
            const char *file = format(c, "%s/%s", dir, program);
            FILE *candidate = fopen(file, "rb");
            if (candidate) {
                fclose(candidate);
                return installation_root(c, file);
            }
            path = end ? end + 1 : NULL;
        }
        return ".";
    }
    const char *dir = slice(c, program, (size_t)(slash - program));
    const char *leaf = strrchr(dir, '/');
    if (same(leaf ? leaf + 1 : dir, "build") || same(leaf ? leaf + 1 : dir, "bin")) {
        return leaf ? slice(c, dir, (size_t)(leaf - dir)) : ".";
    }
    return dir;
}
void write_preprocessed(Context *c, const char *path, const Vec *tokens) {
    if (!path || same(path, "-")) {
        pp_print(c, stdout, tokens);
        if (fflush(stdout)) {
            io_error(c, "stdout");
        }
        return;
    }
    size_t serial = 0;
    FILE *out = NULL;
    const char *stage = NULL;
    while (!out) {
        stage = format(c, "%s.tmp.%zu", path, serial);
        out = fopen(stage, "wbx");
        if (!out) {
            int error = errno;
            FILE *existing = fopen(stage, "rb");
            if (!existing) {
                errno = error;
                io_error(c, stage);
            }
            if (fclose(existing)) {
                io_error(c, stage);
            }
        }
        serial = add_size(c, serial, 1);
    }
    pp_print(c, out, tokens);
    bool error = ferror(out) != 0;
    if (fclose(out) || error || rename(stage, path)) {
        int err = errno;
        remove(stage);
        errno = err;
        io_error(c, path);
    }
}
const char *stem(Context *c, const char *s) {
    const char *base = strrchr(s, '/');
    base = base ? base + 1 : s;
    const char *ext = strrchr(base, '.');
    return ext ? slice(c, base, (size_t)(ext - base)) : base;
}
void no_alias(Context *c, Driver *d, const char *path) {
    const char *a = normalize_path(c, path);
    for (size_t j = 0; j < d->inputs.len; j++) {
        if (same(a, normalize_path(c, d->inputs.data[j]))) {
            c->status = 2;
            fail(c, NULL, "output aliases input: %s", path);
        }
    }
}
Bytes read_file(Context *c, const char *path) {
    FILE *f = c->input = fopen(path, "rb");
    if (!f) {
        io_error(c, path);
    }
    Bytes b = {0};
    unsigned char buf[8192];
    size_t n;
    while ((n = fread(buf, 1, sizeof buf, f))) {
        put_bytes(c, &b, buf, n);
    }
    bool bad = ferror(f) != 0;
    c->input = NULL;
    if (fclose(f) || bad) {
        io_error(c, path);
    }
    return b;
}
FILE *open_stage(Context *c, const char *path) {
    const char *key = normalize_path(c, path);
    for (Stage *s = c->stages; s; s = s->next) {
        if (same(normalize_path(c, s->path), key) || same(normalize_path(c, s->tmp), key)) {
            c->status = 2;
            fail(c, NULL, "output paths overlap: %s", path);
        }
    }
    Stage *file = NEW(c, Stage);
    size_t id = 0;
    FILE *f = NULL;
    const char *tmp = NULL;
    do {
        tmp = format(c, "%s.tmp.%zu", path, id++);
        f = fopen(tmp, "wbx");
        if (!f) {
            FILE *old = fopen(tmp, "rb");
            if (!old) {
                io_error(c, tmp);
            }
            fclose(old);
        }
    } while (!f);
    *file = (Stage){path, tmp, c->stages};
    c->stages = file;
    return f;
}
const char *stage_file(Context *c, const char *path, Bytes data) {
    FILE *f = open_stage(c, path);
    const char *tmp = c->stages->tmp;
    bool bad = data.len && fwrite(data.data, 1, data.len, f) != data.len;
    if (fclose(f) || bad) {
        remove(tmp);
        io_error(c, path);
    }
    return tmp;
}
void write_file(Context *c, const char *path, Bytes data) {
    stage_file(c, path, data);
}
void commit_files(Context *c) {
    for (Stage *file = c->stages; file; file = file->next) {
        if (rename(file->tmp, file->path)) {
            io_error(c, file->path);
        }
        file->tmp = NULL;
    }
}
char *host_getcwd(char *buf, size_t size) {
#ifdef __DUALCC__
    return __dc_getcwd(buf, size);
#else
    return getcwd(buf, size);
#endif
}
static int make_directory(const char *path) {
#ifdef __DUALCC__
    return __dc_mkdir(path);
#else
    if (!mkdir(path, 0777)) {
        return 0;
    }
    struct stat st;
    if (errno != EEXIST || stat(path, &st)) {
        return -1;
    }
    if (!S_ISDIR(st.st_mode)) {
        errno = ENOTDIR;
        return -1;
    }
    return 0;
#endif
}
void directories(Context *c, const char *dir) {
    char *path = slice(c, dir, strlen(dir));
    for (char *p = path; *p;) {
        if (*p == '/') {
            p++;
            continue;
        }
        while (*p && *p != '/') {
            p++;
        }
        char end = *p;
        *p = 0;
        if (make_directory(path)) {
            io_error(c, path);
        }
        *p = end;
    }
}
void executable(Context *c, const char *path) {
#ifdef __DUALCC__
    int error = __dc_executable(path);
#else
    int error = chmod(path, 0755);
#endif
    if (error) {
        io_error(c, path);
    }
}
