/* SPDX-License-Identifier: Apache-2.0 */
#include "check.h"
#include <string.h>
#include <wchar.h>
#include <wctype.h>
#include <uchar.h>
#include <locale.h>
#include <time.h>
#include <errno.h>
#include <inttypes.h>
static void dates(void) {
    struct timespec ts;
    CHECK(timespec_get(&ts, TIME_UTC) == TIME_UTC && ts.tv_nsec >= 0 && ts.tv_nsec < 1000000000);
    time_t now;
    CHECK(time(&now) != -1 && clock() != -1);
    time_t epoch = 0;
    struct tm *start = gmtime(&epoch);
    CHECK(start && start->tm_year == 70 && start->tm_wday == 4 &&
          !strcmp(asctime(start), "Thu Jan  1 00:00:00 1970\n"));
    CHECK(!strcmp(ctime(&epoch), "Thu Jan  1 00:00:00 1970\n"));
    struct tm leap = {
        .tm_year = 100, .tm_mon = 2, .tm_mday = 0, .tm_hour = 12, .tm_min = 34, .tm_sec = 56};
    time_t t = mktime(&leap);
    CHECK(t == 951827696 && leap.tm_mon == 1 && leap.tm_mday == 29 && leap.tm_yday == 59);
    CHECK(localtime(&t)->tm_wday == 2 && difftime(t, epoch) == 951827696);
    char text[128];
    wchar_t wide[128];
    CHECK(strftime(text, 128, "%F %T %j %a %b %z %Z %r", &leap));
    CHECK(!strcmp(text, "2000-02-29 12:34:56 060 Tue Feb +0000 UTC 12:34:56 PM"));
    CHECK(!strftime(text, 4, "%Y", &leap));
    time_t jan = 1609459200;
    CHECK(wcsftime(wide, 128, L"%G-W%V-%u %g %U %W %x %X", gmtime(&jan)));
    CHECK(!wcscmp(wide, L"2020-W53-5 20 00 00 01/01/21 00:00:00"));
    time_t before = -1;
    struct tm old = *gmtime(&before);
    CHECK(old.tm_year == 69 && old.tm_mon == 11 && old.tm_mday == 31 && mktime(&old) == -1);
}
static void unicode(void) {
    CHECK(setlocale(LC_ALL, "C.UTF-8"));
    mbstate_t state = {0};
    char buf[64];
    const char *face = "\xf0\x9f\x98\x80";
    char16_t first, second;
    char32_t cp;
    CHECK(mbrtoc16(&first, face, 2, &state) == (size_t)-2 && !mbsinit(&state));
    CHECK(mbrtoc16(&first, face + 2, 2, &state) == 2 && first == 0xd83d && !mbsinit(&state));
    CHECK(mbrtoc16(&second, "", 1, &state) == (size_t)-3 && second == 0xde00 && mbsinit(&state));
    CHECK(!c16rtomb(buf, first, &state) && c16rtomb(buf, second, &state) == 4 &&
          !memcmp(buf, face, 4));
    CHECK(mbrtoc32(&cp, face, 4, &state) == 4 && cp == 0x1f600 && c32rtomb(buf, cp, &state) == 4);
    CHECK(c32rtomb(buf, 0x110000, &state) == (size_t)-1 && errno == EILSEQ);
    CHECK(mbrlen("\xc0\x80", 2, &state) == (size_t)-1);
    CHECK(mbrlen("\xed\xa0\x80", 3, &state) == (size_t)-1);
    CHECK(btowc('a') == 'a' && wctob('b') == 'b' && wctob(0x3042) == EOF);
    wchar_t w[48];
    const char *p = "Aあ😀";
    CHECK(mbsrtowcs(w, &p, 2, &state) == 2 && w[1] == L'あ' && p);
    CHECK(mbsrtowcs(w + 2, &p, 10, &state) == 1 && !p && !wcscmp(w, L"Aあ😀"));
    const wchar_t *q = w;
    CHECK(wcsrtombs(buf, &q, 64, &state) == 8 && !q && !strcmp(buf, "Aあ😀"));
    CHECK(mblen("あ", 3) == 3 && mbtowc(w, "あ", 3) == 3 && wctomb(buf, *w) == 3);
    CHECK(mbstowcs(w, "あい", 48) == 2 && wcstombs(buf, w, 64) == 6 && !strcmp(buf, "あい"));
    CHECK(iswalpha(L'日') && iswctype(L'X', wctype("upper")) &&
          towctrans(L'X', wctrans("tolower")) == 'x');
    CHECK(iswlower(L'ä') && towupper(L'ä') == L'Ä' && iswspace(0x3000) && !iswalpha(WEOF));
    CHECK(iswpunct('!') && iswxdigit('B') && iswgraph('1') && iswprint(' ') && iswblank('\t') &&
          iswcntrl('\n'));
}
static void wide_io(void) {
    wchar_t s[128], word[20];
    int n;
    double d;
    CHECK(swprintf(s, 128, L"%ls %d %.2f", L"東京", 42, 1.25) == 10);
    CHECK(swscanf(s, L"%ls %d %lf", word, &n, &d) == 3 && !wcscmp(word, L"東京") && n == 42 &&
          d == 1.25);
    CHECK(swprintf(s, 2, L"abc") < 0);
    CHECK(wcstol(L"-15", NULL, 10) == -15 && wcstod(L"0x1.4p2", NULL) == 5 &&
          wcstoimax(L"-7", NULL, 10) == -7);
    CHECK(wcstoumax(L"ff", NULL, 16) == 255);
    wcscpy(s, L"ab");
    wcscat(s, L"cd");
    wmemmove(s + 1, s, 5);
    CHECK(!wcscmp(s, L"aabcd") && wcsstr(s, L"bc") == s + 2 && wcschr(s, L'd') == s + 4);
    wchar_t *rest;
    CHECK(!wcscmp(wcstok(s, L"b", &rest), L"aa") && !wcscmp(wcstok(NULL, L"b", &rest), L"cd"));
    FILE *f = tmpfile();
    CHECK(f && fwide(f, 0) == 0 && fwide(f, 1) > 0);
    CHECK(setlocale(LC_CTYPE, "C"));
    CHECK(fwprintf(f, L"%ls %d\n", L"日本", 22) == 6);
    rewind(f);
    CHECK(fgetwc(f) == L'日' && ungetwc(L'日', f) == L'日' && getwc(f) == L'日');
    fpos_t pos;
    CHECK(!fgetpos(f, &pos) && fgetwc(f) == L'本' && !fsetpos(f, &pos) && fgetwc(f) == L'本');
    CHECK(fwscanf(f, L"%d", &n) == 1 && n == 22);
    rewind(f);
    CHECK(fgetws(s, 128, f) && !wcscmp(s, L"日本 22\n"));
    CHECK(!fclose(f));
}
int main(void) {
    dates();
    unicode();
    wide_io();
    return 0;
}
