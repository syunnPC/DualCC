/* SPDX-License-Identifier: Apache-2.0 */
#include "internal.h"

char *__dc_getcwd(char *buf, size_t n) {
    return __dc_result(__dualcc_syscall("getcwd", buf, n)) < 0 ? NULL : buf;
}
int __dc_mkdir(const char *path) {
    long r = __dualcc_syscall("mkdirat", DC_AT_FDCWD, path, 0777);
    if (r != -DC_EXIST) {
        return (int)__dc_result(r);
    }
    long fd =
        __dc_result(__dualcc_syscall("openat", DC_AT_FDCWD, path, DC_O_PATH | DC_O_DIRECTORY, 0));
    return fd < 0 ? -1 : (int)__dc_result(__dualcc_syscall("close", fd));
}
int __dc_executable(const char *path) {
    long fd = __dc_result(__dualcc_syscall("openat", DC_AT_FDCWD, path, DC_O_RDONLY, 0));
    if (fd < 0) {
        return -1;
    }
    long r = __dualcc_syscall("fchmod", fd, 0755);
    long closed = __dualcc_syscall("close", fd);
    return (int)__dc_result(r < 0 ? r : closed);
}
