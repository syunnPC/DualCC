#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
set -euo pipefail
export LC_ALL=C SOURCE_DATE_EPOCH=1700000000

root=$PWD
out=build/selfhost
qemu=${QEMU_AARCH64:-qemu-aarch64}
AARCH64_SYSROOT=$(sh tests/arm-loader.sh root)
test -n "$AARCH64_SYSROOT" || { echo "Set AARCH64_SYSROOT for the Arm loader" >&2; exit 1; }
export AARCH64_SYSROOT
lake=${LAKE:-lake}
jobs=${SELFHOST_JOBS:-4}
examples=tests/libc/examples
sources=(src/*.c)
library=(stdlib/src/*.c)
host=(build/dualcc --sysroot "$root")
flags=(--strict-machine --report --name dualcc -Iinclude)

command -v "$qemu" >/dev/null
command -v "$lake" >/dev/null
command -v wine64 >/dev/null
rm -rf "$out"
mkdir -p "$out"

wait_all() {
    local pid status=0
    for pid in "$@"; do
        wait "$pid" || status=$?
    done
    return "$status"
}

check_compiler() {
    local dir=$1 file
    build/check_image "$dir/amd64/dualcc" "$dir/arm64/dualcc"
    grep -Fq '"machine":{"offset":18,"amd64":62,"arm64":183}' "$dir/manifest.json"
    grep -Fq '"differences":[]' "$dir/manifest.json"
    if [[ $dir != "$out/stage1" ]]; then
        for file in amd64/dualcc arm64/dualcc common.bin manifest.json; do
            cmp "$out/stage1/$file" "$dir/$file"
        done
    fi
    sha256sum "$dir"/{amd64,arm64}/dualcc
}

rebuild() (
    dir=$out/$1
    shift
    cc=("$@" --sysroot "$root" --stdlib-source)
    echo "Building $dir with $*"
    mkdir -p "$dir/src" "$dir/stdlib/src"
    # Compile even the library units unreachable from the driver. For the actual
    # link, force the compiler to load its selected startup and libc from source.
    printf '%s\0' "${library[@]}" | xargs -0 -P "$jobs" -I{} "${cc[@]}" -c {} -o "$dir/{}.dco"
    printf '%s\0' "${sources[@]}" | xargs -0 -P "$jobs" -I{} "${cc[@]}" -Iinclude -c {} -o "$dir/{}.dco"
    objects=()
    for src in "${sources[@]}"; do
        objects+=("$dir/$src.dco")
    done
    if [[ $dir == "$out/stage1" ]]; then
        for src in "${library[@]}"; do
            name=${src##*/}
            cmp "build/stdlib/${name%.c}.dco" "$dir/$src.dco"
        done
    else
        for src in "${sources[@]}" "${library[@]}"; do
            cmp "$out/stage1/$src.dco" "$dir/$src.dco"
        done
    fi
    echo "Linking $dir from ${#objects[@]} compiler units after rebuilding ${#library[@]} library units"
    "${cc[@]}" "${flags[@]}" -o "$dir" "${objects[@]}"
    check_compiler "$dir"
)

# Use the same ordered C inputs for direct translation and separate compilation.
sha256sum build/dualcc
rebuild stage1 build/dualcc
"${host[@]}" "${flags[@]}" --stdlib-source -o "$out/direct" "${sources[@]}"
check_compiler "$out/direct"
"${host[@]}" "${flags[@]}" -o "$out/cached" "${sources[@]}"
check_compiler "$out/cached"

dump_examples() (
    stage=$out/$1
    shift
    for name in core jump; do
        dir=$stage/$name
        mkdir -p "$dir"
        "$@" --sysroot "$root" --nostdlib --strict-machine --pie --dump-ir "$dir/ir.jsonl" \
            --dump-lowering "$dir/lower.jsonl" -o "$dir" "tests/execute/$name.c"
        build/check_image "$dir/amd64/$name" "$dir/arm64/$name"
        "$dir/amd64/$name"
        "$qemu" "$dir/arm64/$name"
    done
)

chain() (
    engine=$1
    shift
    first=("$@" "$out/stage1/$engine/dualcc")
    (
        direct=$out/direct-$engine
        "${first[@]}" --sysroot "$root" --stdlib-source "${flags[@]}" -o "$direct" "${sources[@]}"
        check_compiler "$direct"
    ) &
    direct_pid=$!
    rebuild "stage2-$engine" "${first[@]}"
    next=("$@" "$out/stage2-$engine/$engine/dualcc")
    dump_examples "stage2-$engine" "${next[@]}" &
    dump_pid=$!
    rebuild "stage3-$engine" "${next[@]}" &
    wait_all "$dump_pid" "$direct_pid" "$!"
)
chain amd64 &
native=$!
chain arm64 "$qemu" &
wait_all "$native" "$!"
for name in core jump; do
    for file in ir.jsonl lower.jsonl "amd64/$name" "arm64/$name"; do
        cmp "$out/stage2-amd64/$name/$file" "$out/stage2-arm64/$name/$file"
    done
done
sha256sum "$out"/stage2-*/{core,jump}/*.jsonl
echo 'All compiler images match across generations. Only e_machine differs within each pair.'

run_example() (
    name=$1
    expected=$2
    shift 2
    "${cc[@]}" --strict-machine --name "$name" -o "$dir" "$@"
    build/check_image "$dir/amd64/$name" "$dir/arm64/$name"
    printf '%b' "$expected" >"$dir/$name.expected"
    "$dir/amd64/$name" <"$out/input" >"$dir/$name.native"
    "$qemu" "$dir/arm64/$name" <"$out/input" >"$dir/$name.qemu"
    cmp "$dir/$name.expected" "$dir/$name.native"
    cmp "$dir/$name.expected" "$dir/$name.qemu"
)

workloads() (
    dir=$out/$1/programs
    shift
    cc=("$@" --sysroot "$root" --stdlib-source)
    mkdir -p "$dir"
    echo "Compiling and executing workloads from $*"
    "${cc[@]}" -E tests/pp/output.c >"$dir/tokens"
    grep -Fq '"Nov 14 2023" "22:13:20"' "$dir/tokens"
    status=0
    "${cc[@]}" --check-only tests/constraints/provenance.c 2>"$dir/error" || status=$?
    test "$status" = 1
    grep -q "expanded from macro 'BAD_TOKEN'" "$dir/error"

    run_example hello 'Hello, Linux!\n' --dump-ir "$dir/ir.jsonl" \
        --dump-lowering "$dir/lower.jsonl" "$examples/hello.c" &
    pids=($!)
    run_example add 'add=42\nmix=41\n' --pie "$examples/add.c" &
    pids+=($!)
    run_example demo 'i=7 x=0.10000000000000001\n' "$examples/demo.c" "$examples/pairs.c" &
    pids+=($!)
    units=("$examples/combined.c" "$examples/width.c" "$examples/folds.c")
    run_example combined 'Shared machine code\nbytes=3\n' "${units[@]}" &
    pids+=($!)
    (
        objects=()
        for src in "${units[@]}"; do
            obj=$dir/${src##*/}.dco
            "${cc[@]}" -c "$src" -o "$obj"
            objects+=("$obj")
        done
        "${cc[@]}" --strict-machine --name combined -o "$dir/objects" "${objects[@]}"
        build/check_image "$dir/objects/amd64/combined" "$dir/objects/arm64/combined"
    ) &
    pids+=($!)
    (
        "${cc[@]}" --strict-machine --kind shared --name probe -o "$dir" tests/link/shared.c
        build/check_image "$dir/amd64/libprobe.so" "$dir/arm64/libprobe.so"
        build/loader "$dir/amd64/libprobe.so"
        sh tests/arm-loader.sh run "$dir/arm64/libprobe.so"
    ) &
    pids+=($!)
    (
        "${cc[@]}" --strict-machine --target windows -o "$dir" tests/link/leaf.c
        "${cc[@]}" --strict-machine --target windows --unwind none --experimental-no-unwind \
            --name pe_windows -o "$dir" tests/link/windows.c 2>"$dir/unwind.log" || {
                cat "$dir/unwind.log" >&2
                exit 1
            }
        grep -q 'experimental PE output without unwind metadata' "$dir/unwind.log"
        for exe in leaf pe_windows; do
            build/check_image "$dir/amd64/$exe.exe" "$dir/arm64/$exe.exe"
        done
    ) &
    wait_all "${pids[@]}" "$!"
    for target in amd64 arm64; do
        cmp "$dir/$target/combined" "$dir/objects/$target/combined"
        readelf -h "$dir/$target/add" | grep -q 'Type:.*DYN'
        readelf -l -d "$dir/$target/add" >"$dir/$target.pie"
        if grep -Eq 'INTERP|NEEDED' "$dir/$target.pie"; then
            echo "Unexpected dynamic dependency in $dir/$target/add" >&2
            exit 1
        fi
    done
)
printf '7 0.1\n' >"$out/input"
workloads stage0 build/dualcc &
baseline=$!
workloads stage3-amd64 "$out/stage3-amd64/amd64/dualcc" &
native=$!
workloads stage3-arm64 "$qemu" "$out/stage3-arm64/arm64/dualcc" &
wait_all "$baseline" "$native" "$!"

export WINEPREFIX="$root/build/wine" WINEDEBUG=-all
for stage in stage0 stage3-amd64 stage3-arm64; do
    dir=$root/$out/$stage/programs
    if [[ $stage != stage0 ]]; then
        for file in {amd64,arm64}/{hello,add,demo,combined,libprobe.so,leaf.exe,pe_windows.exe} \
                    ir.jsonl lower.jsonl tokens error; do
            cmp "$out/stage0/programs/$file" "$dir/$file"
        done
        (cd lean && "$lake" exe verify "$dir/ir.jsonl" "$dir/lower.jsonl" \
            "$dir/amd64/hello" "$dir/arm64/hello")
    fi
    for spec in leaf:42 pe_windows:24; do
        status=0
        wine64 "$dir/amd64/${spec%:*}.exe" >"$dir/wine.out" 2>"$dir/wine.err" || status=$?
        if [[ $status != "${spec#*:}" ]]; then
            cat "$dir/wine.err" >&2
            echo "$stage $spec returned $status" >&2
            exit 1
        fi
    done
    grep -q Windows "$dir/wine.out"
done
echo 'Hosted programs, PIE, shared ABI, PE pairs and Lean replay passed.'
