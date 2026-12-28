#!/bin/sh
# SPDX-License-Identifier: Apache-2.0
set -eu
export SOURCE_DATE_EPOCH=0
ccbin=${DUALCC:-build/dualcc}
count=0
accept() {
    "$ccbin" --check-only "$@"
    count=$((count+1))
}
reject() {
    expected=$1
    shift
    code=0
    "$ccbin" "$@" >build/test.out 2>build/test.err || code=$?
    if [ "$code" != "$expected" ] || ! grep -q 'error:' build/test.err; then
        echo "unexpected result ($code): $*" >&2
        cat build/test.err >&2
        exit 1
    fi
    count=$((count+1))
}
build/check_shift
build/check_frontend
accept build/limits.c
for file in tests/pp/phases.c tests/pp/macros.c tests/syntax/*.c tests/types/model.c tests/eval/*.c; do
    accept "$file"
done
accept -I tests/pp/i --sysroot tests/pp/root -DCHOICE=1 -U CHOICE -D CHOICE=7 -DREMOVE -UREMOVE tests/pp/includes.c
accept tests/types/left.c tests/types/right.c
accept --target windows --kind shared --strict-machine --unwind abi --name module -- tests/syntax/control.c
for file in tests/constraints/*.c; do
    reject 1 --check-only "$file"
    grep -Eq ':[0-9]+:[0-9]+: error:' build/test.err || { echo "$file: missing location" >&2; exit 1; }
done
reject 1 --check-only tests/constraints/provenance.c
grep -q "expanded from macro 'BAD_TOKEN'" build/test.err
grep -q "expanded from macro 'CALCULATE'" build/test.err
grep -q 'included from here' build/test.err
reject 1 --check-only tests/types/left.c tests/types/conflict.c
"$ccbin" -c tests/syntax/control.c -o build/control.dco
accept build/control.dco
reject 1 --kind exe --pie --report --dump-ir build/x --dump-lowering build/y tests/syntax/control.c
reject 2 -E tests/pp/macros.c tests/pp/phases.c
reject 2 --check-only --target other tests/pp/phases.c
reject 2 --check-only build/does-not-exist.c
reject 2 -E -o tests/pp/./macros.c tests/pp/macros.c
cp tests/pp/macros.c build/alias.c
reject 2 -E -o "$PWD/build/alias.c" build/alias.c
cmp tests/pp/macros.c build/alias.c
(
    actual=$PWD
    export PWD=/stale
    reject 2 -E -o "$actual/build/alias.c" build/alias.c
    cmp tests/pp/macros.c build/alias.c
)
(
    component=$(printf '%0160d' 0)
    dir="build/$component/$component"
    mkdir -p "$dir/build"
    cp build/alias.c "$dir/alias.c"
    case "$ccbin" in /*) ;; *) ccbin="$PWD/$ccbin" ;; esac
    cd "$dir"
    reject 2 -E -o "$PWD/alias.c" alias.c
    grep -q 'output aliases input' build/test.err
)
reject 2 -E -o build/alias.c --report tests/pp/output.c
cmp tests/pp/macros.c build/alias.c
mkdir -p build/prefix/bin build/prefix/include
cp "$ccbin" build/prefix/bin/dualcc
cp tests/pp/i/remote.h build/prefix/include/dualcc_fixture.h
original=$ccbin
ccbin=build/prefix/bin/dualcc
reject 1 -E tests/pp/no_native.c
"$ccbin" -E --sysroot build/prefix tests/pp/no_native.c >build/explicit
ccbin=$original
cat >build/expected <<'EOF'
A B 3 + M ( 3 )
"\"x\" + '\\n'"
9
>=
"mapped.c" 88 "Jan  1 1970" "00:00:00"
EOF
"$ccbin" -E tests/pp/output.c >build/tokens
cmp build/expected build/tokens
"$ccbin" -E -obuild/tokens tests/pp/output.c
cmp build/expected build/tokens
reject 1 -E -o build/tokens tests/constraints/pp_error.c
cmp build/expected build/tokens
printf '%s driver cases passed, including translation limits, plus literal and AST checks\n' "$count"

qemu=${QEMU_AARCH64:-qemu-aarch64}
AARCH64_SYSROOT=$(sh tests/arm-loader.sh root)
export AARCH64_SYSROOT
pair=build/pair
common() {
    build/check_image "$pair/amd64/$1" "$pair/arm64/$1"
}
run_pair() {
    name=$1
    shift
    "$ccbin" --strict-machine -o "$pair" --name "$name" "$@"
    common "$name"
    "$pair/amd64/$name" >build/amd64.stdout
    "$qemu" "$pair/arm64/$name" >build/arm64.stdout
    cmp build/amd64.stdout build/arm64.stdout
}
{
    echo '/* SPDX-License-Identifier: Apache-2.0 */'
    echo 'int main(void) {int n=257;switch(n){'
    j=0
    while [ "$j" -lt 512 ]; do
        echo "case $j: return n!=$j;"
        j=$((j+1))
    done
    echo 'default:return 1;}}'
} >build/switch.c
run_pair many --pie build/switch.c
(
    dir="build/with spaces/quote's/child"
    PATH=/no-utilities "$ccbin" --nostdlib --strict-machine --name leaf -o "$dir" tests/link/leaf.c
    test -x "$dir/amd64/leaf" && test -x "$dir/arm64/leaf"
    reject 2 --nostdlib -o build/alias.c/subdir tests/link/leaf.c
)
for fixture in tests/execute/*.c tests/abi/*.c tests/fp/*.c tests/link/crt.c; do
    name=$(basename "$fixture" .c)
    "$ccbin" -c -o "build/$name.dco" "$fixture"
    build/check_ir "build/$name.dco" linux
    run_pair "$name" "build/$name.dco"
    run_pair "$name" --pie "$fixture"
done
"$ccbin" --kind shared --strict-machine -o "$pair" tests/execute/aligned.c
common libaligned.so
for target in amd64 arm64; do
    python3 tests/elf_sections.py "$pair/$target/aligned" "$pair/$target/libaligned.so"
done
(
    export TMPDIR="$PWD/build/tmp dir"
    mkdir -p "$TMPDIR"
    run_pair tmpdir tests/link/tmpdir.c
    export TMPDIR=$(python3 -c 'print("t" * 4096)')
    "$pair/amd64/tmpdir"
    "$qemu" "$pair/arm64/tmpdir"
)
write_unit() {
    printf '%s\n' '/* SPDX-License-Identifier: Apache-2.0 */' "$2" >"build/$1.c"
    "$ccbin" -c "build/$1.c" -o "build/$1.dco"
}
sh tests/offset.sh
run_pair offset --nostdlib build/offset.dco
write_unit plain 'int probe(); int main(void) {return 0;}'
for prototype in 'double probe(void)' 'unsigned probe(void)' 'int probe(char)' 'int probe(short)' \
    'int probe(float)' 'int probe(_Bool)' 'int probe(int, ...)'; do
    write_unit typed "$prototype;"
    reject 1 build/plain.dco build/typed.dco
    grep -q 'conflicting types for probe' build/test.err
    reject 1 build/typed.dco build/plain.dco
done
write_unit typed 'int probe(int, double);'
run_pair promoted build/plain.dco build/typed.dco
write_unit distinct 'int probe(long, double);'
reject 1 build/typed.dco build/plain.dco build/distinct.dco
write_unit plain 'const int *probe(); int main(void) {return 0;}'
write_unit typed 'int *probe(void);'
reject 1 build/plain.dco build/typed.dco
write_unit typed 'const int *probe(void);'
run_pair qualified build/plain.dco build/typed.dco
write_unit plain 'int (*probe())(int); int main(void) {return 0;}'
write_unit typed 'int (*probe(void))(long);'
reject 1 build/plain.dco build/typed.dco
"$ccbin" -c tests/link/left.c -o build/left.dco
run_pair multi --pie build/left.dco tests/link/right.c
reject 1 build/left.dco tests/link/left.c
reject 1 --target windows build/left.dco
reject 1 --kind exe build/left.dco
run_pair core --nostdlib --pie --report --dump-lowering build/lower.jsonl --dump-ir build/full.dco tests/execute/core.c
build/check_ir build/full.dco linux
check_packets() {
    build/check_image "$pair/amd64/core" "$pair/arm64/core" "$1" "$pair/common.bin"
}
check_packets build/lower.jsonl
grep -q '"differences":\[\]' "$pair/manifest.json"
for target in amd64 arm64; do
    llvm-objdump -d --no-show-raw-insn "$pair/$target/core" >"build/$target.dis"
    if grep -Eq '<unknown>|\(bad\)|[[:space:]](cpuid|mrs|b\.[a-z]+|cbnz|tbz|tbnz|jne|jnz)[[:space:]]' "build/$target.dis"; then
        echo "unexpected instruction in $target" >&2
        exit 1
    fi
done
for change in 's/90448d90/90448d91/' 's/"arm64"/"x64"/' '/"label"/s/"0000/"ffff/' '/"entry"/s/",[0-9][0-9]*,\[/",999999999,[/'; do
    sed "$change" build/lower.jsonl >build/bad.lower
    if check_packets build/bad.lower 2>/dev/null; then
        echo "undetected dump edit $change" >&2
        exit 1
    fi
done
cp "$pair/arm64/core" build/wrong
printf '\000' | dd of=build/wrong bs=1 seek=18 conv=notrunc 2>/dev/null
if build/check_image "$pair/amd64/core" build/wrong 2>/dev/null; then exit 1; fi
for change in 's/"dcc-ir",1/"dcc-ir",2/' 's/"block",0/"block",1/' 's/"ret",[0-9]/"ret",999999/' 's/"i",0/"i",00/'; do
    sed "$change" build/full.dco >build/broken.dco
    reject 1 --check-only build/broken.dco
done
"$ccbin" --kind shared --strict-machine -o "$pair" tests/link/shared.c
common libshared.so
readelf -Wd "$pair/arm64/libshared.so" | grep -q '(INIT)'
build/loader "$pair/amd64/libshared.so"
if test -n "$AARCH64_SYSROOT"; then
    sh tests/arm-loader.sh run "$pair/arm64/libshared.so"
else
    echo "SKIP Arm glibc loader (set AARCH64_SYSROOT)"
fi
printf 'prior output' >build/prior
cp build/prior build/unwind.dco
reject 1 --target windows --strict-machine --dump-ir build/unwind.dco -o "$pair" tests/link/windows.c
cmp build/prior build/unwind.dco
reject 1 --target windows --unwind none -o "$pair" tests/link/windows.c
"$ccbin" --target windows --kind shared --strict-machine -o "$pair" tests/link/leaf.c
common leaf.dll
llvm-readobj --coff-exports "$pair/arm64/leaf.dll" | grep -q 'Name: main'
"$ccbin" --target windows --strict-machine -o "$pair" tests/link/leaf.c
common leaf.exe
for fixture in tests/link/windows.c tests/link/pe_align.c tests/abi/arguments.c tests/abi/rollback.c; do
    "$ccbin" --target windows --unwind none --experimental-no-unwind --strict-machine -o "$pair" "$fixture" 2>build/unwind.err
    grep -q 'warning: experimental' build/unwind.err
    common "$(basename "$fixture" .c).exe"
done
llvm-readobj --coff-imports --coff-basereloc "$pair/arm64/windows.exe" >build/pe.read
grep -q DIR64 build/pe.read
grep -q ExitProcess build/pe.read
reject 2 --pe-import user32.dll:MessageBoxA tests/link/imports.c
reject 2 --target windows --pe-import broken tests/link/imports.c
reject 2 --target windows --pe-import other.dll:CustomFunction tests/link/imports.c tests/link/custom.def
reject 1 --target windows --check-only tests/execute/aligned.c
reject 1 --target windows -c tests/execute/aligned.c -o build/pe_big.dco
grep -q 'exceeds section alignment' build/test.err
"$ccbin" --target windows --strict-machine --unwind none --experimental-no-unwind \
    --pe-import user32.dll:MessageBoxA --pe-import another.dll:Extra \
    -o "$pair" tests/link/custom.def tests/link/imports.c 2>build/imports.err
common imports.exe
for target in amd64 arm64; do
    llvm-readobj --coff-imports "$pair/$target/imports.exe" >build/custom.read
    awk '/Name:/ {dll=$2} /Symbol:/ {print dll, $2}' build/custom.read >build/custom.names
    grep -Fxq 'user32.dll MessageBoxA' build/custom.names
    grep -Fxq 'custom.dll CustomFunction' build/custom.names
    grep -Fxq 'custom.dll custom_data' build/custom.names
    grep -Fxq 'another.dll Extra' build/custom.names
    grep -Fxq 'kernel32.dll ExitProcess' build/custom.names
done
if command -v wine64 >/dev/null; then
    export WINEPREFIX="$PWD/build/wine" WINEDEBUG=-all
    for spec in leaf:42 windows:24 pe_align:0 arguments:0 rollback:0; do
        status=0
        wine64 "$pair/amd64/${spec%:*}.exe" >build/wine.out 2>build/wine.err || status=$?
        test "$status" = "${spec#*:}" || { cat build/wine.err >&2; exit 1; }
        if test "$status" = 24; then grep -q Windows build/wine.out; fi
    done
else
    echo "SKIP Wine execution"
fi
echo "DCC1, fixed and PIE execution, shared ABI, packet and PE checks passed"

for header in stdlib/include/*.h; do
    base=${header##*/}
    {
        echo '/* SPDX-License-Identifier: Apache-2.0 */'
        printf '#include <%s>\n#include <%s>\n' "$base" "$base"
        echo 'int main(void) {return 0;}'
    } >build/isolated.c
    run_pair "include_${base%.h}" build/isolated.c
done
for fixture in tests/libc/*.c; do
    name=$(basename "$fixture" .c)
    if test "$name" = assertion; then
        run_pair "libc_$name" "$fixture" 2>build/assertion.err
        test "$(grep -c 'assertion.c:.*main: assertion failed: value != 0' build/assertion.err)" = 2
    else
        run_pair "libc_$name" "$fixture"
    fi
    case "$name" in
        stdlib|quick) printf 'first\nlast\n' >build/expected; cmp build/expected build/amd64.stdout ;;
    esac
done
"$ccbin" --stdlib-source --strict-machine --name libc_headers -o build/source tests/libc/headers.c
build/check_image build/source/amd64/libc_headers build/source/arm64/libc_headers
for target in amd64 arm64; do
    cmp "build/source/$target/libc_headers" "$pair/$target/libc_headers"
done
echo "26 hosted headers, library execution and source/object equality passed"

examples=tests/libc/examples
example() {
    label=$1
    expected_status=$2
    printf '%b' "$3" >build/expected
    shift 3
    "$ccbin" --strict-machine --name "$label" -o "$pair" "$examples/$label.c" "$@"
    common "$label"
    for target in amd64 arm64; do
        status=0
        if test "$target" = amd64; then
            "$pair/$target/$label" <build/input >build/actual || status=$?
        else
            "$qemu" "$pair/$target/$label" <build/input >build/actual || status=$?
        fi
        test "$status" = "$expected_status" || { echo "$label on $target returned $status" >&2; exit 1; }
        cmp build/actual build/expected
    done
}
printf '7 0.1\n' >build/input
example constant 42 ''
example add 0 'add=42\nmix=41\n'
example hello 0 'Hello, Linux!\n'
example width 0 '' "$examples/check_width.c"
example call 3 '' "$examples/width.c"
example folds 0 '' "$examples/check_folds.c"
example pairs 0 '' "$examples/check_pairs.c"
example demo 0 'i=7 x=0.10000000000000001\n' "$examples/pairs.c"
example combined 0 'Shared machine code\nbytes=3\n' "$examples/width.c" "$examples/folds.c"
for label in width folds pairs; do
    "$ccbin" --strict-machine --kind shared -o "$pair" "$examples/$label.c"
    common "lib$label.so"
done
build/loader "$pair/amd64/libwidth.so" "$pair/amd64/libfolds.so" "$pair/amd64/libpairs.so"
if test -n "$AARCH64_SYSROOT"; then
    sh tests/arm-loader.sh run "$pair/arm64/libwidth.so" "$pair/arm64/libfolds.so" "$pair/arm64/libpairs.so"
fi
echo "Nine example pairs passed on both engines"
