#!/bin/sh
# SPDX-License-Identifier: Apache-2.0
set -eu

# Runtime libraries and development objects can live in different directories.
find_lib() {
    for dir in lib lib64 usr/lib lib/aarch64-linux-gnu usr/lib/aarch64-linux-gnu; do
        if test -f "$root/$dir/$1"; then
            printf '%s\n' "/$dir/$1"
            return
        fi
    done
    return 1
}

probe() {
    root=${1%/}
    crt=$(find_lib crt1.o) || return 1
    crti=$(find_lib crti.o) || return 1
    crtn=$(find_lib crtn.o) || return 1
    if interp=$(find_lib ld-linux-aarch64.so.1); then
        libc=$(find_lib libc.so.6) || return 1
        nonshared=$(find_lib libc_nonshared.a) || return 1
    else
        interp=$(find_lib ld-musl-aarch64.so.1) || return 1
        libc=$(find_lib libc.so) || return 1
        nonshared=
    fi
}

discover() {
    if test -n "${AARCH64_SYSROOT:-}"; then
        probe "$AARCH64_SYSROOT"
        return
    fi
    for candidate in /usr/aarch64-linux-gnu /usr/lib/aarch64-linux-gnu /usr/aarch64-linux-musl; do
        if probe "$candidate"; then return; fi
    done
    # A multiarch installation can put the objects directly in the triplet directory.
    if test -f /usr/lib/aarch64-linux-gnu/crt1.o && probe /; then return; fi
    candidate=$(aarch64-linux-gnu-gcc -print-sysroot 2>/dev/null) || return 1
    test -n "$candidate" && probe "$candidate"
}

if ! discover; then
    if test "$1" = root && test -z "${AARCH64_SYSROOT:-}"; then exit 0; fi
    echo "Incomplete AArch64 loader sysroot (set AARCH64_SYSROOT)" >&2
    exit 1
fi
case "$1" in
    root) printf '%s\n' "${root:-/}" ;;
    build)
        cc=${ARM_CC:-clang}
        ld=${ARM_LD:-ld.lld}
        src=$2 out=$3
        set --
        case "${cc##*/}" in
            *clang*)
                target=aarch64-linux-gnu
                if test -z "$nonshared"; then target=aarch64-linux-musl; fi
                set -- --target="$target"
                ;;
        esac
        "$cc" "$@" --sysroot="${root:-/}" -isystem "$root/include" \
            -isystem "$root/usr/include/aarch64-linux-gnu" -c "$src" -o "$out.o"
        set -- "$root$crt" "$root$crti" "$out.o" "$root$libc"
        if test -n "$nonshared"; then set -- "$@" "$root$nonshared" "$root$interp"; fi
        "$ld" --dynamic-linker "$interp" -o "$out" "$@" "$root$crtn"
        ;;
    run)
        shift
        exec "${QEMU_AARCH64:-qemu-aarch64}" -L "${root:-/}" -E "LD_LIBRARY_PATH=${libc%/*}" build/loader-arm "$@"
        ;;
    *) exit 2 ;;
esac
