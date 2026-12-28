/* SPDX-License-Identifier: Apache-2.0 */
#ifndef TEST_CHECK_H
#define TEST_CHECK_H
#include <stdio.h>
#include <stdlib.h>
#define CHECK(test)                                                                                \
    do {                                                                                           \
        if (!(test)) {                                                                             \
            fprintf(stderr, "%s:%d failed %s\n", __FILE__, __LINE__, #test);                       \
            exit(1);                                                                               \
        }                                                                                          \
    } while (0)
#endif
