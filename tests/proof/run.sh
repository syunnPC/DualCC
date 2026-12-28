#!/bin/sh
# SPDX-License-Identifier: Apache-2.0
set -eu
root=$PWD
lake=${LAKE:-lake}
check_pair() {
    name=$1
    file=$2
    shift 2
    dir="$root/build/proof/$name"
    mkdir -p "$dir"
    build/dualcc --strict-machine --name "$name" -o "$dir" \
        --dump-ir "$dir/ir.jsonl" --dump-lowering "$dir/lower.jsonl" "$@" || return 1
    (cd lean && "$lake" exe verify "$dir/ir.jsonl" "$dir/lower.jsonl" \
        "$dir/amd64/$file" "$dir/arm64/$file")
}
check_pair leaf leaf.exe --target windows tests/link/leaf.c
check_pair leafdll leafdll.dll --target windows --kind shared tests/link/leaf.c
check_pair fixed fixed --nostdlib tests/execute/integer.c
check_pair core core --nostdlib --pie tests/execute/core.c
check_pair jump jump --nostdlib tests/execute/jump.c
check_pair signals signals --nostdlib tests/execute/signals.c
check_pair abi abi --nostdlib tests/abi/arguments.c
check_pair hello hello tests/libc/examples/hello.c
check_pair add add --pie tests/libc/examples/add.c
check_pair demo demo tests/libc/examples/demo.c tests/libc/examples/pairs.c
check_pair probe libprobe.so --kind shared tests/link/shared.c
check_pair fp fp --nostdlib tests/fp/reference.c
check_pair rollback rollback --nostdlib tests/abi/rollback.c
for fixture in tests/link/windows.c tests/abi/arguments.c tests/abi/rollback.c; do
    name=pe_$(basename "$fixture" .c)
    check_pair "$name" "$name.exe" --target windows --unwind none --experimental-no-unwind "$fixture" 2>"build/proof/$name.log" || {
        cat "build/proof/$name.log" >&2
        exit 1
    }
    grep -q 'experimental PE output without unwind metadata' "build/proof/$name.log"
done
check_pair aligned aligned --nostdlib --pie tests/execute/aligned.c
check_pair aligned_dso libaligned_dso.so --nostdlib --kind shared tests/execute/aligned.c
for target in amd64 arm64; do
    python3 tests/elf_sections.py "build/proof/aligned/$target/aligned" \
        "build/proof/aligned_dso/$target/libaligned_dso.so"
done
check_pair static_aggregate static_aggregate --nostdlib --pie tests/execute/static_aggregate.c
DUALCC=build/dualcc sh tests/offset.sh
check_pair offset offset --nostdlib build/offset.dco
check_pair imports imports.exe --target windows --unwind none --experimental-no-unwind \
    --pe-import user32.dll:MessageBoxA --pe-import another.dll:Extra \
    tests/link/custom.def tests/link/imports.c 2>build/proof/imports.log || {
        cat build/proof/imports.log >&2
        exit 1
    }
grep -q 'experimental PE output without unwind metadata' build/proof/imports.log
python3 tests/proof/mutate.py
