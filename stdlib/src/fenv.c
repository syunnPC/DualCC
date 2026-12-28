/* SPDX-License-Identifier: Apache-2.0 */
#include "internal.h"
const fenv_t __dc_default = {FE_TONEAREST, 0};
int fegetround(void) {
    return __dualcc_fenv(0, 0);
}
int __dc_rounds(void) {
    static const int map[] = {1, 3, 2, 0};
    return map[fegetround()];
}
int fesetround(int r) {
    if ((unsigned)r > 3) {
        return -1;
    }
    return __dualcc_fenv(2, r);
}
int fetestexcept(int m) {
    return __dualcc_fenv(1, 0) & m & FE_ALL_EXCEPT;
}
int fesetexceptflag(const fexcept_t *flags, int m) {
    if (m & ~FE_ALL_EXCEPT) {
        return -1;
    }
    return __dualcc_fenv(3, (__dualcc_fenv(1, 0) & ~m) | (*flags & m));
}
int fegetexceptflag(fexcept_t *f, int m) {
    *f = fetestexcept(m);
    return (m & ~FE_ALL_EXCEPT) ? -1 : 0;
}
int feclearexcept(int m) {
    int v = 0;
    return fesetexceptflag(&v, m);
}
int feraiseexcept(int m) {
    return fesetexceptflag(&m, m);
}
int fegetenv(fenv_t *e) {
    e->__round = fegetround();
    e->__flags = fetestexcept(FE_ALL_EXCEPT);
    return 0;
}
int feholdexcept(fenv_t *e) {
    fegetenv(e);
    return feclearexcept(FE_ALL_EXCEPT);
}
int fesetenv(const fenv_t *e) {
    if (e->__flags & ~FE_ALL_EXCEPT || fesetround(e->__round)) {
        return -1;
    }
    return __dualcc_fenv(3, e->__flags);
}
int feupdateenv(const fenv_t *e) {
    int f = fetestexcept(FE_ALL_EXCEPT);
    return fesetenv(e) ? -1 : feraiseexcept(f);
}
