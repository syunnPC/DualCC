/* SPDX-License-Identifier: Apache-2.0 */
enum { RTLD_NOW = 2, RTLD_LOCAL = 0 };
extern void *dlopen(const char *, int);
extern void *dlsym(void *, const char *);
extern int dlclose(void *);
#include <string.h>
typedef struct {
    double f;
    long i;
} Mixed;
typedef struct {
    long a, b, c;
} Wide;
static unsigned finish(unsigned x) {
    return x + 1;
}
static int examples(char **paths) {
    void *width = dlopen(paths[0], RTLD_NOW | RTLD_LOCAL);
    void *folds = dlopen(paths[1], RTLD_NOW | RTLD_LOCAL);
    void *pairs = dlopen(paths[2], RTLD_NOW | RTLD_LOCAL);
    if (!width || !folds || !pairs) {
        return 6;
    }
    unsigned (*bytes)(unsigned);
    unsigned (*fold)(const unsigned *, size_t, unsigned, unsigned (*)(unsigned));
    double (*dot)(unsigned, ...);
    void *p = dlsym(width, "byte_width32");
    memcpy(&bytes, &p, sizeof bytes);
    p = dlsym(folds, "fold_then");
    memcpy(&fold, &p, sizeof fold);
    p = dlsym(pairs, "dot_pairs");
    memcpy(&dot, &p, sizeof dot);
    unsigned a[] = {1, 2, 4};
    if (!bytes || !fold || !dot || bytes(65536) != 3 || fold(a, 3, 8, finish) != 16 ||
        dot(3u, 2, 0.25, 4, 0.5, -1, 2.5) != 0) {
        return 7;
    }
    return dlclose(pairs) || dlclose(folds) || dlclose(width);
}
int main(int argc, char **argv) {
    if (argc == 4) {
        return examples(argv + 1);
    }
    if (argc != 2) {
        return 1;
    }
    void *h = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if (!h) {
        return 2;
    }
    int (*probe)(void);
    long (*sum)(long, ...);
    Mixed (*mixed)(Mixed);
    Wide (*wide)(Wide);
    void *p = dlsym(h, "probe");
    memcpy(&probe, &p, sizeof probe);
    p = dlsym(h, "sum");
    memcpy(&sum, &p, sizeof sum);
    p = dlsym(h, "mixed");
    memcpy(&mixed, &p, sizeof mixed);
    p = dlsym(h, "wide");
    memcpy(&wide, &p, sizeof wide);
    if (!probe || !sum || !mixed || !wide || probe() != 66) {
        return 3;
    }
    Mixed x = mixed((Mixed){3.25, 1234});
    Wide y = wide((Wide){-1, 45, 6789});
    if (x.f != 3.25 || x.i != 1235 || y.a != -1 || y.b != 45 || y.c != 6789) {
        return 4;
    }
    if (sum(99L, 1L, 2L, 3L, 4L, 5L, 6L, 7L, 8L, 9L, 10., 11., 12., 13., 14., 15., 16., 17., 18.) !=
        49) {
        return 5;
    }
    return dlclose(h);
}
