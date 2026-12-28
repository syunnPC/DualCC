/* SPDX-License-Identifier: Apache-2.0 */
#include "check.h"
#include <string.h>
#include <stdint.h>
#include <stddef.h>
#include <inttypes.h>
#include <stdarg.h>
#include <math.h>
static int output(char *s, size_t n, const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    int r = vsnprintf(s, n, fmt, ap);
    va_end(ap);
    return r;
}
static int input(const char *s, const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    int r = vsscanf(s, fmt, ap);
    va_end(ap);
    return r;
}
int main(void) {
    char name[L_tmpnam], other[L_tmpnam], s[256], buf[16];
    CHECK(tmpnam(name) && tmpnam(other) && strcmp(name, other));
    FILE *f = fopen(name, "w+bx");
    CHECK(f && !fopen(name, "wx"));
    CHECK(setvbuf(f, buf, _IOFBF, sizeof buf) == 0);
    CHECK(fwrite("alpha\nbeta\n", 2, 5, f) == 5 && ftell(f) == 10);
    fpos_t pos;
    CHECK(!fgetpos(f, &pos) && fputc('\n', f) == '\n');
    CHECK(!fseek(f, 0, SEEK_SET));
    CHECK(fgetc(f) == 'a' && ungetc('A', f) == 'A' && ftell(f) == 0);
    CHECK(fgets(s, sizeof s, f) && !strcmp(s, "Alpha\n"));
    CHECK(fread(s, 1, 4, f) == 4 && !memcmp(s, "beta", 4));
    CHECK(!fsetpos(f, &pos) && getc(f) == '\n' && getc(f) == EOF && feof(f));
    clearerr(f);
    CHECK(!feof(f) && !ferror(f));
    rewind(f);
    CHECK(!fputs("ALPHA", f) && !fflush(f));
    CHECK(!fclose(f) && !rename(name, other));
    f = fopen(other, "r");
    CHECK(f && fgets(s, sizeof s, f) && !strcmp(s, "ALPHA\n"));
    CHECK(fputc('x', f) == EOF && ferror(f));
    clearerr(f);
    CHECK(!fclose(f) && !remove(other));
    f = tmpfile();
    CHECK(f);
    int n = 0;
    long long ll;
    size_t z;
    unsigned long t;
    double a, b, c, d;
    int written = fprintf(f, "%lld %zu %tx %a %.4g %.2e %.3f %s%n", -1234567890123LL, (size_t)50,
                          (uintptr_t)0xabc, 1.25, 123.0, 0.125, 0.25, "ok", &n);
    CHECK(written == n);
    CHECK(ftell(f) == n);
    rewind(f);
    CHECK(fscanf(f, "%lld %zu %tx %la %lg %le %lf %2s", &ll, &z, &t, &a, &b, &c, &d, s) == 8);
    CHECK(ll == -1234567890123LL && z == 50 && t == 0xabc && a == 1.25 && b == 123 && c == 0.125 &&
          d == 0.25 && !strcmp(s, "ok"));
    CHECK(fscanf(f, "%d", &n) == EOF);
    CHECK(!fclose(f));
    CHECK(output(s, sizeof s, "%+06d|%-4s|%#.4x|%#.0o|%hhd|%.*s|%c|%%", 23, "hi", 42u, 0u, -1, 2,
                 "abc", '!') > 0);
    CHECK(!strcmp(s, "+00023|hi  |0x002a|0|-1|ab|!|%"));
    CHECK(snprintf(s, 4, "abcdef") == 6 && !strcmp(s, "abc") && snprintf(NULL, 0, "%10d", 1) == 10);
    CHECK(sprintf(s, "%.0f %.0f %.2f %a %G %E", 2.5, 3.5, 0.125, 0.5, 123.0, 1.0) > 0);
    CHECK(!strcmp(s, "2 4 0.12 0x1p-1 123 1.000000E+00"));
    void *p = NULL;
    snprintf(s, sizeof s, "%p", (void *)&p);
    CHECK(sscanf(s, "%p", &p) == 1 && p == &p);
    int val;
    unsigned oct;
    char end[6];
    signed char h;
    short sh;
    CHECK(input("abc 12 0x2a 077 -5 44!", "%3[a-z] %*d %i %o %hhd %hd%n%1[^a]", s, &val, &oct, &h,
                &sh, &n, end) == 6);
    CHECK(!strcmp(s, "abc") && val == 42 && oct == 63 && h == -5 && sh == 44 && !strcmp(end, "!") &&
          n == 21);
    CHECK(sscanf("1eZ", "%lf", &d) == 0 && sscanf("", "%d", &val) == EOF);
    f = tmpfile();
    CHECK(f);
    f = freopen(name, "w+", f);
    CHECK(f);
    setbuf(f, NULL);
    CHECK(putc('q', f) == 'q');
    rewind(f);
    CHECK(fgetc(f) == 'q' && !fclose(f) && !remove(name));
    return 0;
}
