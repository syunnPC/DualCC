/* SPDX-License-Identifier: Apache-2.0 */
#include "local.h"
#define INC(x) <x.h>
#include INC(remote)
#define H "sys.h"
#include H
#include <direct.h>
_Static_assert(LOCAL + REMOTE + SYSTEM + DIRECT == 26, "include chain");
#if !defined(CHOICE) || CHOICE != 7 || defined(REMOVE)
#error command line
#endif
