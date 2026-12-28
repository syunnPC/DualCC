/* SPDX-License-Identifier: Apache-2.0 */
#include <assert.h>
#include <ctype.h>
#include <errno.h>
#include <fenv.h>
#include <float.h>
#include <inttypes.h>
#include <iso646.h>
#include <limits.h>
#include <locale.h>
#include <math.h>
#include <setjmp.h>
#include <signal.h>
#include <stdalign.h>
#include <stdarg.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdnoreturn.h>
#include <string.h>
#include <tgmath.h>
#include <time.h>
#include <uchar.h>
#include <wchar.h>
#include <wctype.h>
#include "check.h"
#define NDEBUG
#include <assert.h>
static int disabled(void) {
    int n = 0;
    assert(++n);
    return n;
}
#undef NDEBUG
#include <assert.h>
#if CHAR_BIT != 8 || CHAR_MIN >= 0 || MB_LEN_MAX != 4 || INT_MAX != INT32_MAX ||                   \
    SIZE_MAX != UINT64_MAX || UINT16_MAX != USHRT_MAX || LONG_MAX != INT64_MAX
#error invalid_integer_limits
#endif
#if !__alignas_is_defined || !__alignof_is_defined || !__bool_true_false_are_defined
#error missing_feature_macros
#endif
static_assert(alignof(max_align_t) == 16 && sizeof(max_align_t) == 16, "fundamental alignment");
static_assert(sizeof(va_list) == 32 && sizeof(jmp_buf) >= 24, "control buffers");
static_assert(sizeof(int_fast16_t) == 4 && sizeof(int_fast8_t) == 1 && sizeof(uintptr_t) == 8,
              "sizes");
static_assert(sizeof(char16_t) == 2 && sizeof(char32_t) == 4 && sizeof(wchar_t) == 4, "characters");
typedef void (*Function)(void);
static Function const functions[] = {(Function)&_Exit,
                                     (Function)&abort,
                                     (Function)&abs,
                                     (Function)&acos,
                                     (Function)&acosf,
                                     (Function)&acosh,
                                     (Function)&acoshf,
                                     (Function)&acoshl,
                                     (Function)&acosl,
                                     (Function)&aligned_alloc,
                                     (Function)&asctime,
                                     (Function)&asin,
                                     (Function)&asinf,
                                     (Function)&asinh,
                                     (Function)&asinhf,
                                     (Function)&asinhl,
                                     (Function)&asinl,
                                     (Function)&at_quick_exit,
                                     (Function)&atan,
                                     (Function)&atan2,
                                     (Function)&atan2f,
                                     (Function)&atan2l,
                                     (Function)&atanf,
                                     (Function)&atanh,
                                     (Function)&atanhf,
                                     (Function)&atanhl,
                                     (Function)&atanl,
                                     (Function)&atexit,
                                     (Function)&atof,
                                     (Function)&atoi,
                                     (Function)&atol,
                                     (Function)&atoll,
                                     (Function)&bsearch,
                                     (Function)&btowc,
                                     (Function)&c16rtomb,
                                     (Function)&c32rtomb,
                                     (Function)&calloc,
                                     (Function)&cbrt,
                                     (Function)&cbrtf,
                                     (Function)&cbrtl,
                                     (Function)&ceil,
                                     (Function)&ceilf,
                                     (Function)&ceill,
                                     (Function)&clearerr,
                                     (Function)&clock,
                                     (Function)&copysign,
                                     (Function)&copysignf,
                                     (Function)&copysignl,
                                     (Function)&cos,
                                     (Function)&cosf,
                                     (Function)&cosh,
                                     (Function)&coshf,
                                     (Function)&coshl,
                                     (Function)&cosl,
                                     (Function)&ctime,
                                     (Function)&difftime,
                                     (Function)&div,
                                     (Function)&erf,
                                     (Function)&erfc,
                                     (Function)&erfcf,
                                     (Function)&erfcl,
                                     (Function)&erff,
                                     (Function)&erfl,
                                     (Function)&exit,
                                     (Function)&exp,
                                     (Function)&exp2,
                                     (Function)&exp2f,
                                     (Function)&exp2l,
                                     (Function)&expf,
                                     (Function)&expl,
                                     (Function)&expm1,
                                     (Function)&expm1f,
                                     (Function)&expm1l,
                                     (Function)&fabs,
                                     (Function)&fabsf,
                                     (Function)&fabsl,
                                     (Function)&fclose,
                                     (Function)&fdim,
                                     (Function)&fdimf,
                                     (Function)&fdiml,
                                     (Function)&feclearexcept,
                                     (Function)&fegetenv,
                                     (Function)&fegetexceptflag,
                                     (Function)&fegetround,
                                     (Function)&feholdexcept,
                                     (Function)&feof,
                                     (Function)&feraiseexcept,
                                     (Function)&ferror,
                                     (Function)&fesetenv,
                                     (Function)&fesetexceptflag,
                                     (Function)&fesetround,
                                     (Function)&fetestexcept,
                                     (Function)&feupdateenv,
                                     (Function)&fflush,
                                     (Function)&fgetc,
                                     (Function)&fgetpos,
                                     (Function)&fgets,
                                     (Function)&fgetwc,
                                     (Function)&fgetws,
                                     (Function)&floor,
                                     (Function)&floorf,
                                     (Function)&floorl,
                                     (Function)&fma,
                                     (Function)&fmaf,
                                     (Function)&fmal,
                                     (Function)&fmax,
                                     (Function)&fmaxf,
                                     (Function)&fmaxl,
                                     (Function)&fmin,
                                     (Function)&fminf,
                                     (Function)&fminl,
                                     (Function)&fmod,
                                     (Function)&fmodf,
                                     (Function)&fmodl,
                                     (Function)&fopen,
                                     (Function)&fprintf,
                                     (Function)&fputc,
                                     (Function)&fputs,
                                     (Function)&fputwc,
                                     (Function)&fputws,
                                     (Function)&fread,
                                     (Function)&free,
                                     (Function)&freopen,
                                     (Function)&frexp,
                                     (Function)&frexpf,
                                     (Function)&frexpl,
                                     (Function)&fscanf,
                                     (Function)&fseek,
                                     (Function)&fsetpos,
                                     (Function)&ftell,
                                     (Function)&fwide,
                                     (Function)&fwprintf,
                                     (Function)&fwrite,
                                     (Function)&fwscanf,
                                     (Function)&getc,
                                     (Function)&getchar,
                                     (Function)&getenv,
                                     (Function)&getwc,
                                     (Function)&getwchar,
                                     (Function)&gmtime,
                                     (Function)&hypot,
                                     (Function)&hypotf,
                                     (Function)&hypotl,
                                     (Function)&ilogb,
                                     (Function)&ilogbf,
                                     (Function)&ilogbl,
                                     (Function)&imaxabs,
                                     (Function)&imaxdiv,
                                     (Function)&isalnum,
                                     (Function)&isalpha,
                                     (Function)&isblank,
                                     (Function)&iscntrl,
                                     (Function)&isdigit,
                                     (Function)&isgraph,
                                     (Function)&islower,
                                     (Function)&isprint,
                                     (Function)&ispunct,
                                     (Function)&isspace,
                                     (Function)&isupper,
                                     (Function)&iswalnum,
                                     (Function)&iswalpha,
                                     (Function)&iswblank,
                                     (Function)&iswcntrl,
                                     (Function)&iswctype,
                                     (Function)&iswdigit,
                                     (Function)&iswgraph,
                                     (Function)&iswlower,
                                     (Function)&iswprint,
                                     (Function)&iswpunct,
                                     (Function)&iswspace,
                                     (Function)&iswupper,
                                     (Function)&iswxdigit,
                                     (Function)&isxdigit,
                                     (Function)&labs,
                                     (Function)&ldexp,
                                     (Function)&ldexpf,
                                     (Function)&ldexpl,
                                     (Function)&ldiv,
                                     (Function)&lgamma,
                                     (Function)&lgammaf,
                                     (Function)&lgammal,
                                     (Function)&llabs,
                                     (Function)&lldiv,
                                     (Function)&llrint,
                                     (Function)&llrintf,
                                     (Function)&llrintl,
                                     (Function)&llround,
                                     (Function)&llroundf,
                                     (Function)&llroundl,
                                     (Function)&localeconv,
                                     (Function)&localtime,
                                     (Function)&log,
                                     (Function)&log10,
                                     (Function)&log10f,
                                     (Function)&log10l,
                                     (Function)&log1p,
                                     (Function)&log1pf,
                                     (Function)&log1pl,
                                     (Function)&log2,
                                     (Function)&log2f,
                                     (Function)&log2l,
                                     (Function)&logb,
                                     (Function)&logbf,
                                     (Function)&logbl,
                                     (Function)&logf,
                                     (Function)&logl,
                                     (Function)&longjmp,
                                     (Function)&lrint,
                                     (Function)&lrintf,
                                     (Function)&lrintl,
                                     (Function)&lround,
                                     (Function)&lroundf,
                                     (Function)&lroundl,
                                     (Function)&malloc,
                                     (Function)&mblen,
                                     (Function)&mbrlen,
                                     (Function)&mbrtoc16,
                                     (Function)&mbrtoc32,
                                     (Function)&mbrtowc,
                                     (Function)&mbsinit,
                                     (Function)&mbsrtowcs,
                                     (Function)&mbstowcs,
                                     (Function)&mbtowc,
                                     (Function)&memchr,
                                     (Function)&memcmp,
                                     (Function)&memcpy,
                                     (Function)&memmove,
                                     (Function)&memset,
                                     (Function)&mktime,
                                     (Function)&modf,
                                     (Function)&modff,
                                     (Function)&modfl,
                                     (Function)&nan,
                                     (Function)&nanf,
                                     (Function)&nanl,
                                     (Function)&nearbyint,
                                     (Function)&nearbyintf,
                                     (Function)&nearbyintl,
                                     (Function)&nextafter,
                                     (Function)&nextafterf,
                                     (Function)&nextafterl,
                                     (Function)&nexttoward,
                                     (Function)&nexttowardf,
                                     (Function)&nexttowardl,
                                     (Function)&perror,
                                     (Function)&pow,
                                     (Function)&powf,
                                     (Function)&powl,
                                     (Function)&printf,
                                     (Function)&putc,
                                     (Function)&putchar,
                                     (Function)&puts,
                                     (Function)&putwc,
                                     (Function)&putwchar,
                                     (Function)&qsort,
                                     (Function)&quick_exit,
                                     (Function)&raise,
                                     (Function)&rand,
                                     (Function)&realloc,
                                     (Function)&remainder,
                                     (Function)&remainderf,
                                     (Function)&remainderl,
                                     (Function)&remove,
                                     (Function)&remquo,
                                     (Function)&remquof,
                                     (Function)&remquol,
                                     (Function)&rename,
                                     (Function)&rewind,
                                     (Function)&rint,
                                     (Function)&rintf,
                                     (Function)&rintl,
                                     (Function)&round,
                                     (Function)&roundf,
                                     (Function)&roundl,
                                     (Function)&scalbln,
                                     (Function)&scalblnf,
                                     (Function)&scalblnl,
                                     (Function)&scalbn,
                                     (Function)&scalbnf,
                                     (Function)&scalbnl,
                                     (Function)&scanf,
                                     (Function)&setbuf,
                                     (Function)&setlocale,
                                     (Function)&setvbuf,
                                     (Function)&signal,
                                     (Function)&sin,
                                     (Function)&sinf,
                                     (Function)&sinh,
                                     (Function)&sinhf,
                                     (Function)&sinhl,
                                     (Function)&sinl,
                                     (Function)&snprintf,
                                     (Function)&sprintf,
                                     (Function)&sqrt,
                                     (Function)&sqrtf,
                                     (Function)&sqrtl,
                                     (Function)&srand,
                                     (Function)&sscanf,
                                     (Function)&strcat,
                                     (Function)&strchr,
                                     (Function)&strcmp,
                                     (Function)&strcoll,
                                     (Function)&strcpy,
                                     (Function)&strcspn,
                                     (Function)&strerror,
                                     (Function)&strftime,
                                     (Function)&strlen,
                                     (Function)&strncat,
                                     (Function)&strncmp,
                                     (Function)&strncpy,
                                     (Function)&strpbrk,
                                     (Function)&strrchr,
                                     (Function)&strspn,
                                     (Function)&strstr,
                                     (Function)&strtod,
                                     (Function)&strtof,
                                     (Function)&strtoimax,
                                     (Function)&strtok,
                                     (Function)&strtol,
                                     (Function)&strtold,
                                     (Function)&strtoll,
                                     (Function)&strtoul,
                                     (Function)&strtoull,
                                     (Function)&strtoumax,
                                     (Function)&strxfrm,
                                     (Function)&swprintf,
                                     (Function)&swscanf,
                                     (Function)&system,
                                     (Function)&tan,
                                     (Function)&tanf,
                                     (Function)&tanh,
                                     (Function)&tanhf,
                                     (Function)&tanhl,
                                     (Function)&tanl,
                                     (Function)&tgamma,
                                     (Function)&tgammaf,
                                     (Function)&tgammal,
                                     (Function)&time,
                                     (Function)&timespec_get,
                                     (Function)&tmpfile,
                                     (Function)&tmpnam,
                                     (Function)&tolower,
                                     (Function)&toupper,
                                     (Function)&towctrans,
                                     (Function)&towlower,
                                     (Function)&towupper,
                                     (Function)&trunc,
                                     (Function)&truncf,
                                     (Function)&truncl,
                                     (Function)&ungetc,
                                     (Function)&ungetwc,
                                     (Function)&vfprintf,
                                     (Function)&vfscanf,
                                     (Function)&vfwprintf,
                                     (Function)&vfwscanf,
                                     (Function)&vprintf,
                                     (Function)&vscanf,
                                     (Function)&vsnprintf,
                                     (Function)&vsprintf,
                                     (Function)&vsscanf,
                                     (Function)&vswprintf,
                                     (Function)&vswscanf,
                                     (Function)&vwprintf,
                                     (Function)&vwscanf,
                                     (Function)&wcrtomb,
                                     (Function)&wcscat,
                                     (Function)&wcschr,
                                     (Function)&wcscmp,
                                     (Function)&wcscoll,
                                     (Function)&wcscpy,
                                     (Function)&wcscspn,
                                     (Function)&wcsftime,
                                     (Function)&wcslen,
                                     (Function)&wcsncat,
                                     (Function)&wcsncmp,
                                     (Function)&wcsncpy,
                                     (Function)&wcspbrk,
                                     (Function)&wcsrchr,
                                     (Function)&wcsrtombs,
                                     (Function)&wcsspn,
                                     (Function)&wcsstr,
                                     (Function)&wcstod,
                                     (Function)&wcstof,
                                     (Function)&wcstoimax,
                                     (Function)&wcstok,
                                     (Function)&wcstol,
                                     (Function)&wcstold,
                                     (Function)&wcstoll,
                                     (Function)&wcstombs,
                                     (Function)&wcstoul,
                                     (Function)&wcstoull,
                                     (Function)&wcstoumax,
                                     (Function)&wcsxfrm,
                                     (Function)&wctob,
                                     (Function)&wctomb,
                                     (Function)&wctrans,
                                     (Function)&wctype,
                                     (Function)&wmemchr,
                                     (Function)&wmemcmp,
                                     (Function)&wmemcpy,
                                     (Function)&wmemmove,
                                     (Function)&wmemset,
                                     (Function)&wprintf,
                                     (Function)&wscanf};
struct example {
    char c;
    struct {
        int data[3];
    } nested;
};
static_assert(offsetof(struct example, nested.data[2]) == 12, "nested offset");
static int variadic(int n, ...) {
    va_list a, b;
    va_start(a, n);
    va_copy(b, a);
    int total = 0;
    for (int i = 0; i < n; i++) {
        int x = va_arg(a, int);
        int y = va_arg(b, int);
        CHECK(x == y);
        total += x;
    }
    va_end(a);
    va_end(b);
    return total;
}
noreturn void die(void) {
    _Exit(1);
}
int main(void) {
    alignas(16) char storage[16];
    CHECK((uintptr_t)storage % 16 == 0);
    for (size_t i = 0; i < sizeof functions / sizeof functions[0]; i++) {
        CHECK(functions[i] != NULL);
    }
    CHECK(!disabled());
    bool ok = true;
    assert(ok);
    unsigned mask = 7;
    mask and_eq 3;
    mask xor_eq 1;
    mask or_eq 4;
    CHECK((ok and not false)or(mask not_eq 6));
    CHECK(((mask bitand 2)bitor 4) == (7 xor 1));
    CHECK((compl mask) == ~6U);
    CHECK(variadic(9, 1, 2, 3, 4, 5, 6, 7, 8, 9) == 45);
    errno = EDOM;
    CHECK(strlen("abc") == 3 && errno == EDOM);
    CHECK(isalnum('7') && isalpha('a') && isblank('\t') && iscntrl(0) && isdigit('8') &&
          isgraph('!'));
    CHECK(islower('g') && isupper('A') && isprint(' ') && ispunct('?') && isspace('\r') &&
          isxdigit('b'));
    CHECK(!isalpha(255) && toupper(EOF) == EOF && tolower('A') == 'a' && toupper('x') == 'X');
    char s[32];
    strcpy(s, "abc");
    strcat(s, "ef");
    strncat(s, "ghi", 2);
    CHECK(!strcmp(s, "abcefgh") && strstr(s, "ef") == s + 3 && strchr(s, 'g') == s + 5);
    memmove(s + 1, s, 8);
    CHECK(!strcmp(s, "aabcefgh") && strrchr(s, 'a') == s + 1);
    CHECK(strspn(s, "ab") == 3 && strcspn(s, "e") == 4 && strpbrk(s, "fh") == s + 5);
    char t[32];
    strncpy(t, s, sizeof t);
    CHECK(!memcmp(t, s, 9) && memchr(t, 'b', 9) == t + 2);
    CHECK(strxfrm(t, s, 32) == 8 && !strcoll(t, s) && !strncmp(t, s, 6));
    CHECK(!strcmp(strtok(t, "e"), "aabc") && !strcmp(strtok(NULL, "e"), "fgh") &&
          !strtok(NULL, "e"));
    CHECK(imaxabs(-15) == 15 && imaxdiv(-13, 5).rem == -3 && strtoimax("-22", NULL, 10) == -22 &&
          strtoumax("ff", NULL, 16) == 255);
    int_fast16_t v;
    snprintf(s, sizeof s, "%" PRIdFAST16, INT16_C(1234));
    CHECK(sscanf(s, "%" SCNdFAST16, &v) == 1 && v == 1234);
    CHECK(!strcmp(setlocale(LC_ALL, NULL), "C") && MB_CUR_MAX == 1);
    CHECK(setlocale(LC_CTYPE, "UTF-8") && MB_CUR_MAX == 4);
    char saved[48];
    strcpy(saved, setlocale(LC_ALL, NULL));
    CHECK(setlocale(LC_ALL, "C") && setlocale(LC_ALL, saved) && MB_CUR_MAX == 4);
    CHECK(!setlocale(LC_ALL, "invalid") && !strcmp(localeconv()->decimal_point, "."));
    return 0;
}
