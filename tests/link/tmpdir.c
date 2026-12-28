/* SPDX-License-Identifier: Apache-2.0 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <errno.h>
int main(void) {
    const char *dir = getenv("TMPDIR");
    char name[L_tmpnam];
    if (!dir) {
        return 1;
    }
    if (strlen(dir) >= L_tmpnam) {
        return tmpnam(name) || errno != ENAMETOOLONG || tmpfile() || errno != ENAMETOOLONG;
    }
    if (!tmpnam(name) || strncmp(name, dir, strlen(dir))) {
        return 2;
    }
    FILE *f = tmpfile();
    return !f || fputc('x', f) == EOF || fclose(f);
}
