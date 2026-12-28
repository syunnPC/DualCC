/* SPDX-License-Identifier: Apache-2.0 */
#ifndef _DUALCC_ISO646_H
#define _DUALCC_ISO646_H
/* C11 7.9 requires each alternative spelling to expand to one operator token. */
#define and &&
#define and_eq &=
#define bitand &/* NOLINT(bugprone-macro-parentheses) */
#define bitor | /* NOLINT(bugprone-macro-parentheses) */
#define compl ~
#define not !
#define not_eq !=
#define or ||
#define or_eq |=
#define xor ^/* NOLINT(bugprone-macro-parentheses) */
#define xor_eq ^=
#endif
