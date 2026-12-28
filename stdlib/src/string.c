/* SPDX-License-Identifier: Apache-2.0 */
#include "internal.h"
#define Unit char
#define Value int
#define Buffer void
#define Code unsigned char
#define S(name) str##name
#define M(name) mem##name
#include "strings.h"
char *strtok(char *restrict s, const char *restrict delim) {
    static char *p;
    return tokenize(s, delim, &p);
}
char *strerror(int e) {
    switch (e) {
        case 0:
            return "Success";
        case 1:
            return "Operation not permitted";
        case 2:
            return "No such file or directory";
        case 3:
            return "No such process";
        case 4:
            return "Interrupted system call";
        case 5:
            return "Input/output error";
        case 9:
            return "Bad file descriptor";
        case 11:
            return "Resource temporarily unavailable";
        case 12:
            return "Cannot allocate memory";
        case 13:
            return "Permission denied";
        case 14:
            return "Bad address";
        case 17:
            return "File exists";
        case 20:
            return "Not a directory";
        case 21:
            return "Is a directory";
        case 22:
            return "Invalid argument";
        case 24:
            return "Too many open files";
        case 27:
            return "File too large";
        case 28:
            return "No space left on device";
        case 29:
            return "Illegal seek";
        case 30:
            return "Read-only file system";
        case 32:
            return "Broken pipe";
        case EDOM:
            return "Numerical argument out of domain";
        case ERANGE:
            return "Numerical result out of range";
        case 36:
            return "File name too long";
        case 39:
            return "Directory not empty";
        case 75:
            return "Value too large";
        case EILSEQ:
            return "Invalid or incomplete multibyte character";
        default:
            return "Unknown error";
    }
}
