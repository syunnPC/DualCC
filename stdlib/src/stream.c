/* SPDX-License-Identifier: Apache-2.0 */
#include "internal.h"
#include <uchar.h>

struct __dc_file {
    FILE *next;
    int fd, flags, mode, orientation, error, eof, writing, own, heap;
    unsigned char *buf;
    size_t cap, first, last, encoding;
    unsigned char pushed[8];
    size_t pending;
    mbstate_t state;
    unsigned char local[BUFSIZ];
};
static FILE standard[3];
FILE *__dc_in = standard, *__dc_out = standard + 1, *__dc_err = standard + 2;
static FILE *streams;

static void reset_stream(FILE *f, int fd, int flags, int heap, FILE *next) {
    memset(f, 0, sizeof *f);
    f->next = next;
    f->fd = fd;
    f->flags = flags;
    f->heap = heap;
    f->buf = f->local;
    f->cap = BUFSIZ;
}
static void attach(FILE *f, int fd, int flags, int heap) {
    reset_stream(f, fd, flags, heap, streams);
    streams = f;
}
void __dc_streams(void) {
    attach(stdin, 0, DC_O_RDONLY, 0);
    attach(stdout, 1, DC_O_WRONLY, 0);
    attach(stderr, 2, DC_O_WRONLY, 0);
    unsigned char term[64];
    if (!__dualcc_syscall("ioctl", 1, DC_TCGETS, term)) {
        stdout->mode = _IOLBF;
    }
    stderr->mode = _IONBF;
}
static int failure(FILE *f, int e) {
    errno = e;
    f->error = 1;
    return EOF;
}
int fwide(FILE *f, int dir) {
    if (!f->orientation) {
        f->orientation = (dir > 0) - (dir < 0);
        if (dir > 0) {
            f->encoding = MB_CUR_MAX;
        }
    }
    return f->orientation;
}
static size_t output(FILE *f, const unsigned char *s, size_t n) {
    size_t total = n;
    while (n) {
        long r = __dualcc_syscall("write", f->fd, s, n);
        if (r == -DC_INTR) {
            continue;
        }
        if (r <= 0) {
            failure(f, r ? (int)-r : DC_IO);
            break;
        }
        s += r;
        n -= r;
    }
    return total - n;
}
static int flush(FILE *f) {
    if (f->writing && f->last) {
        size_t written = output(f, f->buf, f->last);
        f->last -= written;
        if (f->last) {
            memmove(f->buf, f->buf + written, f->last);
            return EOF;
        }
    }
    return 0;
}
int fflush(FILE *f) {
    if (!f) {
        int r = 0;
        for (f = streams; f; f = f->next) {
            if (flush(f)) {
                r = EOF;
            }
        }
        return r;
    }
    if (f->writing) {
        return flush(f);
    }
    size_t n = f->last - f->first + f->pending;
    if (n && __dc_result(__dualcc_syscall("lseek", f->fd, -(long)n, SEEK_CUR)) < 0) {
        return EOF;
    }
    f->first = f->last = f->pending = 0;
    return 0;
}
int setvbuf(FILE *restrict f, char *restrict buf, int mode, size_t n) {
    if ((unsigned)mode > _IONBF || fflush(f)) {
        return -1;
    }
    int own = 0;
    if (mode == _IONBF || !n) {
        buf = NULL;
        n = BUFSIZ;
    }
    if (!buf && n > BUFSIZ) {
        buf = malloc(n);
        if (!buf) {
            return -1;
        }
        own = 1;
    }
    if (f->own) {
        free(f->buf);
    }
    f->own = own;
    f->buf = buf ? (unsigned char *)buf : f->local;
    f->cap = n;
    f->mode = mode;
    return 0;
}
void setbuf(FILE *restrict f, char *restrict buf) {
    setvbuf(f, buf, buf ? _IOFBF : _IONBF, BUFSIZ);
}
static int mode_flags(const char *s) {
    char mode = *s;
    if (mode != 'r' && mode != 'w' && mode != 'a') {
        return -1;
    }
    s++;
    int binary = *s == 'b';
    s += binary;
    int update = *s == '+';
    s += update;
    if (!binary && *s == 'b') {
        s++;
    }
    int flags = update ? DC_O_RDWR : mode == 'r' ? DC_O_RDONLY : DC_O_WRONLY;
    if (mode != 'r') {
        flags |= DC_O_CREAT | (mode == 'w' ? DC_O_TRUNC : DC_O_APPEND);
    }
    if (mode == 'w' && *s == 'x') {
        flags |= DC_O_EXCL;
        s++;
    }
    return *s ? -1 : flags;
}
static int open_file(const char *path, int flags) {
    if (flags < 0) {
        errno = DC_INVAL;
        return -1;
    }
    return (int)__dc_result(__dualcc_syscall("openat", DC_AT_FDCWD, path, flags, 0666));
}
FILE *fopen(const char *restrict path, const char *restrict mode) {
    int flags = mode_flags(mode), fd = open_file(path, flags);
    if (fd < 0) {
        return NULL;
    }
    FILE *f = malloc(sizeof *f);
    if (!f) {
        __dualcc_syscall("close", fd);
        return NULL;
    }
    attach(f, fd, flags, 1);
    return f;
}
static int detach(FILE *f) {
    FILE **p = &streams;
    while (*p != f) {
        p = &(*p)->next;
    }
    *p = f->next;
    int r = flush(f);
    if (__dc_result(__dualcc_syscall("close", f->fd)) < 0) {
        r = EOF;
    }
    if (f->own) {
        free(f->buf);
    }
    return r;
}
int fclose(FILE *f) {
    int r = detach(f);
    if (f->heap) {
        free(f);
    }
    return r;
}
void __dc_closeall(void) {
    while (streams) {
        fclose(streams);
    }
}
FILE *freopen(const char *restrict path, const char *restrict mode, FILE *restrict f) {
    int heap = f->heap, flags = mode_flags(mode);
    flush(f);
    char name[48];
    if (!path && flags >= 0 && !(flags & DC_O_TRUNC)) {
        long old = __dc_result(__dualcc_syscall("fcntl", f->fd, DC_F_GETFL, 0));
        if (old < 0) {
            fclose(f);
            return NULL;
        }
        if ((old & DC_O_ACCMODE) == (flags & DC_O_ACCMODE)) {
            long status = (old & ~DC_O_APPEND) | (flags & DC_O_APPEND);
            if (status != old &&
                __dc_result(__dualcc_syscall("fcntl", f->fd, DC_F_SETFL, status)) < 0) {
                fclose(f);
                return NULL;
            }
            /* Restart seekable streams and allow pipes to keep their current position. */
            __dualcc_syscall("lseek", f->fd, 0, SEEK_SET);
            if (f->own) {
                free(f->buf);
            }
            reset_stream(f, f->fd, flags, heap, f->next);
            return f;
        }
    }
    if (!path && flags >= 0) {
        snprintf(name, sizeof name, "/proc/self/fd/%d", f->fd);
        path = name;
    }
    int fd = open_file(path, flags);
    int orig = f->fd;
    detach(f);
    if (fd < 0) {
        if (heap) {
            free(f);
        }
        return NULL;
    }
    if (fd != orig && __dualcc_syscall("dup3", fd, orig, 0) >= 0) {
        __dualcc_syscall("close", fd);
        fd = orig;
    }
    attach(f, fd, flags, heap);
    return f;
}
int remove(const char *path) {
    long r = __dualcc_syscall("unlinkat", DC_AT_FDCWD, path, 0);
    if (r == -DC_ISDIR) {
        r = __dualcc_syscall("unlinkat", DC_AT_FDCWD, path, DC_AT_REMOVEDIR);
    }
    return (int)__dc_result(r);
}
int rename(const char *old, const char *newpath) {
    return (int)__dc_result(__dualcc_syscall("renameat", DC_AT_FDCWD, old, DC_AT_FDCWD, newpath));
}
static int temporary_path(char *dst) {
    static unsigned long counter;
    const char *dir = getenv("TMPDIR");
    if (!dir || !*dir) {
        dir = "/tmp";
    }
    const char *sep = dir[strlen(dir) - 1] == '/' ? "" : "/";
    int n = snprintf(dst, L_tmpnam, "%s%sdc-%lx-%lx", dir, sep,
                     __dc_random ^ __dualcc_syscall("getpid"), counter++);
    if (n >= L_tmpnam) {
        errno = ENAMETOOLONG;
        return 0;
    }
    return n >= 0;
}
char *tmpnam(char *dst) {
    static char name[L_tmpnam];
    if (!dst) {
        dst = name;
    }
    for (int j = 0; j < DC_TMP_ATTEMPTS; j++) {
        if (!temporary_path(dst)) {
            return NULL;
        }
        long r = __dualcc_syscall("faccessat", DC_AT_FDCWD, dst, 0);
        if (r == -DC_NOENT) {
            return dst;
        }
        if (r < 0) {
            __dc_result(r);
            return NULL;
        }
    }
    errno = DC_EXIST;
    return NULL;
}
FILE *tmpfile(void) {
    char name[L_tmpnam];
    for (int j = 0; j < DC_TMP_ATTEMPTS; j++) {
        if (!temporary_path(name)) {
            return NULL;
        }
        FILE *f = fopen(name, "w+bx");
        if (f) {
            if (remove(name)) {
                fclose(f);
                return NULL;
            }
            return f;
        }
        if (errno != DC_EXIST) {
            return NULL;
        }
    }
    errno = DC_EXIST;
    return NULL;
}
static int read_byte(FILE *f) {
    if (f->writing) {
        if (flush(f)) {
            return EOF;
        }
        f->writing = 0;
    }
    if (f->pending) {
        return f->pushed[--f->pending];
    }
    if (f->eof) {
        return EOF;
    }
    if (f->first == f->last) {
        if (f == stdin) {
            for (FILE *p = streams; p; p = p->next) {
                if (p->mode == _IOLBF) {
                    flush(p);
                }
            }
        }
        long r;
        do {
            r = __dualcc_syscall("read", f->fd, f->buf, f->mode == _IONBF ? 1 : f->cap);
        } while (r == -DC_INTR);
        if (r < 0) {
            return failure(f, (int)-r);
        }
        if (!r) {
            f->eof = 1;
            return EOF;
        }
        f->first = 0;
        f->last = r;
    }
    return f->buf[f->first++];
}
static int push_byte(FILE *f, int c) {
    if (c == EOF || f->pending == sizeof f->pushed) {
        return EOF;
    }
    f->eof = 0;
    f->pushed[f->pending++] = (unsigned char)c;
    return (unsigned char)c;
}
static int begin_write(FILE *f) {
    if (!(f->flags & DC_O_ACCMODE)) {
        return failure(f, DC_BADF);
    }
    if (!f->writing) {
        if (fflush(f)) {
            return EOF;
        }
        f->writing = 1;
    }
    return 0;
}
static int write_byte(FILE *f, unsigned char c) {
    if (begin_write(f) || (f->last == f->cap && flush(f))) {
        return EOF;
    }
    if (f->mode == _IONBF) {
        return output(f, &c, 1) == 1 ? c : EOF;
    }
    f->buf[f->last++] = c;
    if ((f->last == f->cap || (f->mode == _IOLBF && c == '\n')) && flush(f)) {
        return EOF;
    }
    return c;
}
int fgetc(FILE *f) {
    return fwide(f, -1) > 0 ? EOF : read_byte(f);
}
int getc(FILE *f) {
    return fgetc(f);
}
int getchar(void) {
    return fgetc(stdin);
}
int ungetc(int c, FILE *f) {
    return fwide(f, -1) > 0 ? EOF : push_byte(f, c);
}
int fputc(int c, FILE *f) {
    return fwide(f, -1) > 0 ? EOF : write_byte(f, (unsigned char)c);
}
int putc(int c, FILE *f) {
    return fputc(c, f);
}
int putchar(int c) {
    return fputc(c, stdout);
}
char *fgets(char *restrict s, int n, FILE *restrict f) {
    int i = 0;
    if (n <= 0) {
        return NULL;
    }
    while (i < n - 1) {
        int c = fgetc(f);
        if (c == EOF) {
            if (!i || f->error) {
                return NULL;
            }
            break;
        }
        s[i++] = (char)c;
        if (c == '\n') {
            break;
        }
    }
    s[i] = 0;
    return s;
}
size_t fread(void *restrict dst, size_t size, size_t count, FILE *restrict f) {
    unsigned char *p = dst;
    if (!size || !count || count > SIZE_MAX / size || fwide(f, -1) > 0) {
        return 0;
    }
    size_t n = size * count, i = 0;
    while (i < n) {
        if (f->first == f->last || f->pending || f->writing) {
            int c = read_byte(f);
            if (c == EOF) {
                break;
            }
            p[i++] = (unsigned char)c;
        } else {
            size_t k = f->last - f->first;
            if (k > n - i) {
                k = n - i;
            }
            memcpy(p + i, f->buf + f->first, k);
            i += k;
            f->first += k;
        }
    }
    return i / size;
}
size_t fwrite(const void *restrict src, size_t size, size_t count, FILE *restrict f) {
    if (!size || !count || count > SIZE_MAX / size || fwide(f, -1) > 0) {
        return 0;
    }
    const unsigned char *p = src;
    size_t n = size * count;
    if (f->mode == _IONBF || (f->mode != _IOLBF && n >= f->cap)) {
        if (begin_write(f) || flush(f)) {
            return 0;
        }
        return output(f, p, n) / size;
    }
    for (size_t i = 0; i < n; i++) {
        if (write_byte(f, p[i]) == EOF) {
            return i / size;
        }
    }
    return count;
}
int fputs(const char *restrict s, FILE *restrict f) {
    size_t n = strlen(s);
    return fwrite(s, 1, n, f) == n ? 0 : EOF;
}
int puts(const char *s) {
    return fputs(s, stdout) == EOF ? EOF : fputc('\n', stdout);
}
void perror(const char *s) {
    const char *msg = strerror(errno);
    if (s && *s) {
        fputs(s, stderr);
        fputs(": ", stderr);
    }
    fputs(msg, stderr);
    fputc('\n', stderr);
}
int feof(FILE *f) {
    return f->eof;
}
int ferror(FILE *f) {
    return f->error;
}
void clearerr(FILE *f) {
    f->error = f->eof = 0;
}
long ftell(FILE *f) {
    if (f->writing && (f->flags & DC_O_APPEND) && flush(f)) {
        return -1;
    }
    long n = __dc_result(__dualcc_syscall("lseek", f->fd, 0, SEEK_CUR));
    if (n < 0) {
        return -1;
    }
    return f->writing ? n + (long)f->last : n - (long)(f->last - f->first + f->pending);
}
int fseek(FILE *f, long off, int whence) {
    if (flush(f)) {
        return -1;
    }
    if (whence == SEEK_CUR && !f->writing) {
        off -= (long)(f->last - f->first + f->pending);
    }
    if (__dc_result(__dualcc_syscall("lseek", f->fd, off, whence)) < 0) {
        return -1;
    }
    f->writing = f->eof = 0;
    f->pending = f->first = f->last = 0;
    memset(&f->state, 0, sizeof f->state);
    return 0;
}
void rewind(FILE *f) {
    fseek(f, 0, SEEK_SET);
    clearerr(f);
}
int fgetpos(FILE *restrict f, fpos_t *restrict p) {
    p->__offset = ftell(f);
    memcpy(p->__state, &f->state, sizeof f->state);
    return p->__offset < 0 ? -1 : 0;
}
int fsetpos(FILE *f, const fpos_t *p) {
    if (fseek(f, p->__offset, SEEK_SET)) {
        return -1;
    }
    memcpy(&f->state, p->__state, sizeof f->state);
    return 0;
}

wint_t fgetwc(FILE *f) {
    if (fwide(f, 1) < 0) {
        return WEOF;
    }
    for (;;) {
        int c = read_byte(f);
        if (c == EOF) {
            if (!mbsinit(&f->state)) {
                failure(f, EILSEQ);
            }
            return WEOF;
        }
        char b = (char)c;
        unsigned wc;
        size_t k = __dc_decode(&wc, &b, 1, &f->state, f->encoding);
        if (k == (size_t)-1) {
            f->error = 1;
            return WEOF;
        }
        if (k != DC_MB_INCOMPLETE) {
            return (wint_t)wc;
        }
    }
}
wint_t getwc(FILE *f) {
    return fgetwc(f);
}
wint_t getwchar(void) {
    return fgetwc(stdin);
}
wint_t fputwc(wchar_t c, FILE *f) {
    if (fwide(f, 1) < 0) {
        return WEOF;
    }
    char b[4];
    size_t n = __dc_encode(b, (unsigned)c, &f->state, f->encoding);
    if (n == (size_t)-1) {
        f->error = 1;
        return WEOF;
    }
    for (size_t i = 0; i < n; i++) {
        if (write_byte(f, (unsigned char)b[i]) == EOF) {
            return WEOF;
        }
    }
    return (wint_t)c;
}
wint_t putwc(wchar_t c, FILE *f) {
    return fputwc(c, f);
}
wint_t putwchar(wchar_t c) {
    return fputwc(c, stdout);
}
wint_t ungetwc(wint_t c, FILE *f) {
    if (c == WEOF || fwide(f, 1) < 0) {
        return WEOF;
    }
    char b[4];
    mbstate_t st = {0};
    size_t n = __dc_encode(b, c, &st, f->encoding);
    if (n > sizeof f->pushed - f->pending) {
        return WEOF;
    }
    while (n) {
        push_byte(f, (unsigned char)b[--n]);
    }
    return c;
}
wchar_t *fgetws(wchar_t *restrict s, int n, FILE *restrict f) {
    int i = 0;
    if (n <= 0) {
        return NULL;
    }
    while (i < n - 1) {
        wint_t c = fgetwc(f);
        if (c == WEOF) {
            if (!i || f->error) {
                return NULL;
            }
            break;
        }
        s[i++] = (wchar_t)c;
        if (c == '\n') {
            break;
        }
    }
    s[i] = 0;
    return s;
}
int fputws(const wchar_t *restrict s, FILE *restrict f) {
    while (*s) {
        if (fputwc(*s++, f) == WEOF) {
            return -1;
        }
    }
    return 0;
}
