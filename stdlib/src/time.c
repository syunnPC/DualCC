/* SPDX-License-Identifier: Apache-2.0 */
#include "internal.h"
#include <time.h>
enum { SECONDS_PER_DAY = 86400, FIELD_CAPACITY = 128 };
static const char *const weekdays[] = {"Sunday",   "Monday", "Tuesday", "Wednesday",
                                       "Thursday", "Friday", "Saturday"};
static const char *const months[] = {"January",   "February", "March",    "April",
                                     "May",       "June",     "July",     "August",
                                     "September", "October",  "November", "December"};
static long floor_div(long n, long d) {
    return n / d - (n % d < 0);
}
static int leap(long y) {
    return y % 4 == 0 && (y % 100 != 0 || y % 400 == 0);
}
static int month_days(long y, int m) {
    static const int sizes[] = {31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31};
    return sizes[m] + (m == 1 && leap(y));
}
static long jan1(long y) {
    long p = y - 1;
    return 365 * p + floor_div(p, 4) - floor_div(p, 100) + floor_div(p, 400) - 719162;
}
static int split(time_t t, struct tm *out) {
    long days = floor_div(t, SECONDS_PER_DAY), sec = t % SECONDS_PER_DAY;
    if (sec < 0) {
        sec += SECONDS_PER_DAY;
    }
    if (days < jan1(1900L + INT_MIN) || days >= jan1(1901L + INT_MAX)) {
        errno = DC_OVERFLOW;
        return 0;
    }
    long y = 1970 + floor_div(days * 400, 146097);
    while (days < jan1(y)) {
        --y;
    }
    while (days >= jan1(y + 1)) {
        ++y;
    }
    int d = (int)(days - jan1(y)), m = 0;
    out->tm_year = (int)(y - 1900);
    out->tm_yday = d;
    out->tm_wday = (int)(((days + 4) % 7 + 7) % 7);
    while (d >= month_days(y, m)) {
        d -= month_days(y, m++);
    }
    out->tm_mon = m;
    out->tm_mday = d + 1;
    out->tm_hour = (int)(sec / 3600);
    out->tm_min = (int)(sec / 60 % 60);
    out->tm_sec = (int)(sec % 60);
    out->tm_isdst = 0;
    return 1;
}
struct tm *gmtime(const time_t *p) {
    static struct tm out;
    return split(*p, &out) ? &out : NULL;
}
struct tm *localtime(const time_t *p) {
    return gmtime(p);
}
static int accumulate(long *total, long value, long factor) {
    if (value > LONG_MAX / factor || value < LONG_MIN / factor) {
        return 0;
    }
    long term = value * factor;
    if ((term > 0 && *total > LONG_MAX - term) || (term < 0 && *total < LONG_MIN - term)) {
        return 0;
    }
    *total += term;
    return 1;
}
time_t mktime(struct tm *v) {
    long adj = floor_div(v->tm_mon, 12), year = 1900L + v->tm_year + adj;
    int mon = (int)(v->tm_mon - adj * 12);
    long days = jan1(year) + v->tm_mday - 1;
    for (int i = 0; i < mon; i++) {
        days += month_days(year, i);
    }
    long t = v->tm_sec;
    if (!accumulate(&t, days, SECONDS_PER_DAY) || !accumulate(&t, v->tm_hour, 3600) ||
        !accumulate(&t, v->tm_min, 60)) {
        errno = EOVERFLOW;
        return (time_t)-1;
    }
    return split(t, v) ? t : -1;
}
int timespec_get(struct timespec *v, int base) {
    if (base != TIME_UTC) {
        return 0;
    }
    return __dc_result(__dualcc_syscall("clock_gettime", DC_CLOCK_REALTIME, v)) < 0 ? 0 : base;
}
time_t time(time_t *p) {
    struct timespec v;
    time_t t = timespec_get(&v, TIME_UTC) ? v.tv_sec : -1;
    if (p) {
        *p = t;
    }
    return t;
}
clock_t clock(void) {
    struct timespec v;
    if (__dc_result(__dualcc_syscall("clock_gettime", DC_CLOCK_PROCESS_CPUTIME_ID, &v)) < 0 ||
        v.tv_sec > (LONG_MAX - v.tv_nsec / 1000) / CLOCKS_PER_SEC) {
        return -1;
    }
    return v.tv_sec * CLOCKS_PER_SEC + v.tv_nsec / 1000;
}
double difftime(time_t a, time_t b) {
    return a >= b ? (double)((unsigned long)a - b) : -(double)((unsigned long)b - a);
}
static int field(char *buf, int code, const struct tm *t) {
    long year = t->tm_year + 1900L;
    int weekday = t->tm_wday ? t->tm_wday : 7;
    long thursday = t->tm_yday + 4L - weekday;
    long iso = year;
    if (thursday < 0) {
        iso--;
        thursday += 365 + leap(iso);
    } else if (thursday >= 365 + leap(year)) {
        iso++;
        thursday -= 365 + leap(year);
    }
    const char *format = NULL;
    int width = 2, pad = '0';
    long x = 0;
    switch (code) {
        case 'a':
        case 'A':
            if ((unsigned)t->tm_wday >= 7) {
                return -1;
            }
            return snprintf(buf, FIELD_CAPACITY, code == 'A' ? "%s" : "%.3s", weekdays[t->tm_wday]);
        case 'b':
        case 'B':
        case 'h':
            if ((unsigned)t->tm_mon >= 12) {
                return -1;
            }
            return snprintf(buf, FIELD_CAPACITY, code == 'B' ? "%s" : "%.3s", months[t->tm_mon]);
        case 'c':
            format = "%a %b %e %T %Y";
            break;
        case 'C':
            x = floor_div(year, 100);
            break;
        case 'd':
            x = t->tm_mday;
            break;
        case 'D':
        case 'x':
            format = "%m/%d/%y";
            break;
        case 'e':
            pad = ' ';
            x = t->tm_mday;
            break;
        case 'F':
            format = "%Y-%m-%d";
            break;
        case 'g':
            x = (iso % 100 + 100) % 100;
            break;
        case 'G':
            width = 4;
            x = iso;
            break;
        case 'H':
            x = t->tm_hour;
            break;
        case 'I':
            x = t->tm_hour % 12;
            if (!x) {
                x = 12;
            }
            break;
        case 'j':
            width = 3;
            x = t->tm_yday + 1L;
            break;
        case 'm':
            x = t->tm_mon + 1L;
            break;
        case 'M':
            x = t->tm_min;
            break;
        case 'n':
            buf[0] = '\n';
            return 1;
        case 'p':
            memcpy(buf, t->tm_hour < 12 ? "AM" : "PM", 2);
            return 2;
        case 'r':
            format = "%I:%M:%S %p";
            break;
        case 'R':
            format = "%H:%M";
            break;
        case 'S':
            x = t->tm_sec;
            break;
        case 't':
            buf[0] = '\t';
            return 1;
        case 'T':
        case 'X':
            format = "%H:%M:%S";
            break;
        case 'u':
            width = 1;
            x = weekday;
            break;
        case 'U':
            x = (t->tm_yday + 7L - t->tm_wday) / 7;
            break;
        case 'V':
            x = thursday / 7 + 1;
            break;
        case 'w':
            width = 1;
            x = t->tm_wday;
            break;
        case 'W':
            x = (t->tm_yday + 8L - weekday) / 7;
            break;
        case 'y':
            x = (year % 100 + 100) % 100;
            break;
        case 'Y':
            width = 4;
            x = year;
            break;
        case 'z':
            if (t->tm_isdst < 0) {
                return 0;
            }
            memcpy(buf, "+0000", 5);
            return 5;
        case 'Z':
            if (t->tm_isdst < 0) {
                return 0;
            }
            memcpy(buf, "UTC", 3);
            return 3;
        case '%':
            buf[0] = '%';
            return 1;
        default:
            return -1;
    }
    if (format) {
        size_t len = strftime(buf, FIELD_CAPACITY, format, t);
        return len ? (int)len : -1;
    }
    return snprintf(buf, FIELD_CAPACITY, pad == '0' ? "%0*ld" : "%*ld", width, x);
}
static size_t render(void *s, size_t n, const void *fmt, const struct tm *t, int wide) {
    size_t pos = 0, i = 0;
    while (pos < n) {
        int c = wide ? ((const wchar_t *)fmt)[i] : ((const unsigned char *)fmt)[i];
        i++;
        if (c != '%') {
            if (wide) {
                ((wchar_t *)s)[pos] = c;
            } else {
                ((char *)s)[pos] = (char)c;
            }
            if (!c) {
                return pos;
            }
            pos++;
            continue;
        }
        do {
            c = wide ? ((const wchar_t *)fmt)[i] : ((const unsigned char *)fmt)[i];
            i++;
        } while (c == 'E' || c == 'O');
        char buf[FIELD_CAPACITY];
        int k = field(buf, c, t);
        if (k < 0 || (size_t)k >= sizeof buf || (size_t)k >= n - pos) {
            return 0;
        }
        for (int j = 0; j < k; j++) {
            if (wide) {
                ((wchar_t *)s)[pos++] = buf[j];
            } else {
                ((char *)s)[pos++] = buf[j];
            }
        }
    }
    return 0;
}
size_t strftime(char *restrict s, size_t n, const char *restrict fmt, const struct tm *restrict t) {
    return render(s, n, fmt, t, 0);
}
size_t wcsftime(wchar_t *restrict s, size_t n, const wchar_t *restrict fmt,
                const struct tm *restrict t) {
    return render(s, n, fmt, t, 1);
}
char *asctime(const struct tm *t) {
    static char buf[64];
    return strftime(buf, sizeof buf, "%a %b %e %T %Y\n", t) ? buf : NULL;
}
char *ctime(const time_t *p) {
    struct tm *t = localtime(p);
    return t ? asctime(t) : NULL;
}
