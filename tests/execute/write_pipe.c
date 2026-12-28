/* SPDX-License-Identifier: Apache-2.0 */
#include <stdio.h>

enum { GETFL = 3, APPEND = 0x400, NONBLOCK = 0x800, PIPE_CHUNK = 4096 };
static char data[3 * PIPE_CHUNK];

int main(void) {
    int fd[2];
    if (__dualcc_syscall("pipe2", fd, NONBLOCK) || __dualcc_syscall("dup3", fd[1], 1, 0) < 0) {
        return 1;
    }
    /* A duplicate sees status changes only if freopen keeps the open file description. */
    if (freopen(NULL, "a", stdout) != stdout) {
        return 6;
    }
    long flags = __dualcc_syscall("fcntl", fd[1], GETFL, 0);
    if (flags < 0 || (flags & (APPEND | NONBLOCK)) != (APPEND | NONBLOCK)) {
        return 7;
    }
    while (__dualcc_syscall("write", fd[1], data, PIPE_CHUNK) == PIPE_CHUNK) {
    }
    if (__dualcc_syscall("read", fd[0], data, PIPE_CHUNK) != PIPE_CHUNK) {
        return 2;
    }
    if (fwrite(data, 3, PIPE_CHUNK, stdout) != PIPE_CHUNK / 3 || !ferror(stdout)) {
        return 3;
    }
    if (__dualcc_syscall("pipe2", fd, 0) || __dualcc_syscall("write", fd[1], "a", 1) != 1) {
        return 4;
    }
    char path[64];
    snprintf(path, sizeof path, "/proc/self/fd/%d", fd[0]);
    FILE *f = fopen(path, "r+");
    if (!f || setvbuf(f, NULL, _IONBF, 0) || fgetc(f) != 'a' || fflush(f) ||
        fwrite("x", 1, 1, f) != 1 || fclose(f)) {
        return 5;
    }
    return 0;
}
