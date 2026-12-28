/* SPDX-License-Identifier: Apache-2.0 */
#ifndef _DUALCC_ERRNO_H
#define _DUALCC_ERRNO_H
extern _Thread_local int __dc_errno;
#define errno __dc_errno
#define EINVAL 22
#define EOVERFLOW 75
#define ENAMETOOLONG 36
#define EDOM 33
#define ERANGE 34
#define EILSEQ 84
#endif
