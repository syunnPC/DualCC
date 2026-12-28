# DualCC

A self-hosting C11 compiler written in C11 that emits paired AMD64 and AArch64 polyglot binaries. Both outputs are byte-for-byte identical except for the 2-byte machine field (`e_machine` in ELF64, `Machine` in PE32+).

There is no runtime ISA detection, architecture dispatch, or bytecode interpreter; both CPUs execute the same `.text` bytes directly. Code generation, ABI marshaling, runtime arithmetic, and per-binary lowering are verified offline in Lean 4.

## Example

```c
#include <stdio.h>

int main(void) {
    puts("Hello, world!");
    return 0;
}
```

```sh
./build/dualcc --strict-machine -o out/hello hello.c
cmp -l out/hello/amd64/hello out/hello/arm64/hello
# 19  76 267

./out/hello/amd64/hello               # Hello, world!
qemu-aarch64 ./out/hello/arm64/hello  # Hello, world!
```

Excerpts from the compiled `main`:

Calling `puts` (`0x439e30..0x439e44`, 20 bytes)

| Address | Bytes | AMD64 | AArch64 |
| --- | --- | --- | --- |
| `0x439e30` | `90 44 8d 90 9e 00 00 10` | `nop`<br>`lea r10d, [rax + 0x1000009e]` | `adrp x16, ...`<br>**`adr x30, 0x439e44`** |
| `0x439e38` | `90 44 8d 90 20 02 1f d6` | `nop`<br>`lea r10d, [rax - 0x29e0fde0]` | `adrp x16, ...`<br>**`br x17`** |
| `0x439e40` | `90 ff 55 90` | `nop`<br>**`call qword ptr [rbp - 0x70]`** | `adrp x16, ...` |

Both architectures call `puts` and return to `0x439e44`.

Returning `0` from `main` (`0x43a464..0x43a488`, 36 bytes)

| Address | Bytes | AMD64 | AArch64 |
| --- | --- | --- | --- |
| `0x43a464` | `48 89 ec 90` | **`mov rsp, rbp`**<br>`nop` | `adrp x8, ...` |
| `0x43a468` | `90 90 5d 90` | `nop; nop`<br>**`pop rbp`**<br>`nop` | `adrp x16, ...` |
| `0x43a46c` | `90 44 8d 90 bf 03 00 91` | `nop`<br>`lea r10d, [rax - 0x6efffc41]` | `adrp x16, ...`<br>**`mov sp, x29`** |
| `0x43a474` | `90 44 8d 90 fd 7b c1 a8` | `nop`<br>`lea r10d, [rax - 0x573e8403]` | `adrp x16, ...`<br>**`ldp x29, x30, [sp], #0x10`** |
| `0x43a47c` | `90 44 8d 90 c0 03 5f d6` | `nop`<br>`lea r10d, [rax - 0x29a0fc40]` | `adrp x16, ...`<br>**`ret`** |
| `0x43a484` | `90 90 c3 90` | `nop; nop`<br>**`ret`**<br>`nop` | `adrp x16, ...` |

## Scope

- Mandatory ISO C11 (LP64) and all 26 mandatory hosted C11 headers (`stdlib/include/`). Optional extensions are omitted (`__STDC_NO_VLA__`, `__STDC_NO_COMPLEX__`, `__STDC_NO_THREADS__`, `__STDC_NO_ATOMICS__`).
- Output formats: Linux ELF64 (`ET_EXEC`, static `--pie`, `DT_INIT` shared libraries) and Windows PE32+ (`.exe`, `.dll`, `--pe-import` and `.def` imports).
- Self-hosting on AMD64 and AArch64 (bit-exact Stage 1-3 fixed point).
- Offline Lean 4.19 proofs (`lean/`, no external dependencies or extra axioms) and an artifact verifier (`lake exe verify`).

## Building

Requires a C11 compiler and GNU `make`.

```sh
make
```

Additional targets:

- `make test`: format check, `clang-tidy`, frontend/IR/image/stdlib tests (requires `clang-format`, `clang-tidy`, `python3`, `qemu-aarch64`, `llvm-objdump`, `llvm-readobj`, `readelf`; `wine64` and `AARCH64_SYSROOT` optional).
- `make lean-verify`: builds Lean proofs, audits axioms, and runs verifier tests (requires Lean `v4.19.0`).
- `make selfhost`: 3-generation dual-ISA bootstrap (requires `bash`, `qemu-aarch64`, `wine64`, Lean `v4.19.0`, and `AARCH64_SYSROOT`).
- `make fmt`, `make lint`, `make check-libc-symbols`, `make unicode-tables`.

## Usage

```sh
# Static PIE / shared library
./build/dualcc --strict-machine --pie -o out/add tests/libc/examples/add.c
./build/dualcc --strict-machine --kind shared -o out/so tests/link/shared.c

# Separate compilation (.dco) and link
./build/dualcc -c tests/link/left.c -o build/left.dco
./build/dualcc --strict-machine -o out/multi build/left.dco tests/link/right.c

# Windows PE32+
./build/dualcc --strict-machine --target windows -o out/win tests/link/leaf.c
./build/dualcc --strict-machine --target windows --unwind none --experimental-no-unwind \
    --pe-import user32.dll:MessageBoxA -o out/imports tests/link/custom.def tests/link/imports.c

# Dump IR/lowering and verify in Lean
./build/dualcc --strict-machine --name hello -o build/verify \
    --dump-ir build/verify/ir.jsonl --dump-lowering build/verify/lower.jsonl \
    tests/libc/examples/hello.c
(cd lean && lake exe verify ../build/verify/ir.jsonl ../build/verify/lower.jsonl \
    ../build/verify/amd64/hello ../build/verify/arm64/hello)
```

## Options

| Option | Description |
| --- | --- |
| `-E` | Preprocess only |
| `-c` | Compile C source to `.dco` (DCC1 IR) |
| `--check-only` | Frontend and IR checks only |
| `-o <path>` | Output file (`-E`/`-c`) or output directory (link; default `out/<target>`) |
| `--name <stem>` | Output binary stem name |
| `-I <dir>` | Add include search directory |
| `-D <name>[=<val>]`, `-U <name>` | Define / undefine macro |
| `--sysroot <dir>` | Override root directory for bundled headers and stdlib |
| `--target <linux\|windows>` | Target OS and binary format (default `linux`) |
| `--kind <auto\|exe\|shared>` | Output kind (default `auto`) |
| `--pie` | Static PIE Linux executable |
| `--nostdlib` | Do not link bundled Linux startup and stdlib |
| `--stdlib-source` | Compile needed stdlib units from source instead of cached `.dco` |
| `--strict-machine` | Fail if paired outputs differ outside the machine field |
| `--report` | Emit `common.bin` and `manifest.json` |
| `--dump-ir <file>` | Write linked DCC1 IR (JSONL) |
| `--dump-lowering <file>` | Write packet-level lowering trace (JSONL) |
| `--pe-import <DLL:SYMBOL>` | Map Windows import symbol to a DLL (`.def` inputs also supported) |
| `--unwind <abi\|none>` | Windows unwind mode (default `abi` on Windows, `none` on Linux) |
| `--experimental-no-unwind` | Allow framed Windows PE output without `.pdata`/`.xdata` |

`__DATE__` and `__TIME__` respect `SOURCE_DATE_EPOCH`.

## Layout

```text
include/dualcc/   Compiler headers
src/              C11 frontend, DCC1 IR, dual-ISA backend, linker, ELF64/PE32+ writers
runtime/          Integer IEEE 754 and memory helpers
stdlib/include/   26 mandatory ISO C11 headers
stdlib/src/       Hosted Linux C11 standard library and startup
lean/             Lean 4.19 proofs, axiom audit, and artifact verifier
tests/            Frontend, execution, ABI, libc, proof, and self-host tests
```

## Limitations

- Hosted C11 stdlib is Linux-only (UTC time, `C`/`UTF-8` locales).
- Windows PE32+ supports frameless leaf binaries by default; framed functions require `--unwind none --experimental-no-unwind` (no `.pdata`/`.xdata` unwind metadata).
- AArch64 Linux tests run under QEMU (glibc); musl userspace and native Windows ARM64 hardware are untested.
- Lean verifies packet, lowering, ABI, and runtime models plus per-binary re-lowering (`lake exe verify`), not C-source-to-IR refinement.

## License

Apache-2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE) (Unicode 16.0.0 data under Unicode-3.0).
