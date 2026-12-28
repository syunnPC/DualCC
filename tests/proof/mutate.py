# SPDX-License-Identifier: Apache-2.0
"""Exercise the checker against inconsistent and coordinated edits."""
import json
from pathlib import Path
import subprocess

root = Path("build/proof")
exe = Path("lean/.lake/build/bin/verify")
temp = root / "mutations"
temp.mkdir(exist_ok=True)


def fixture(name, filename):
    path = root / name
    return [path / "ir.jsonl", path / "lower.jsonl",
            path / "amd64" / filename, path / "arm64" / filename]


def reject(label, files, changes):
    inputs = files.copy()
    for index, data in changes.items():
        inputs[index] = temp / str(index)
        inputs[index].write_bytes(data)
    run = subprocess.run([exe, *inputs], capture_output=True, text=True)
    if run.returncode != 1 or not run.stderr.strip():
        raise SystemExit(f"{label} expected clean rejection, got {run}")
    print(f"rejected {label} ({run.stderr.strip()})")


def flip(data, i):
    result = bytearray(data)
    result[i] ^= 1
    return result


def record(data, row, new):
    def line(obj):
        return (json.dumps(obj, separators=(",", ":")) + "\n").encode()
    assert line(row) in data and row != new
    return data.replace(line(row), line(new), 1)


core = fixture("core", "core")
ir, dump, x, a = [p.read_bytes() for p in core]
rows = [json.loads(line) for line in dump.splitlines()]
packets = [r for r in rows if r[0] == "packet"]
for family in "XAPC":
    row = next(r for r in packets if r[2] == family)
    address = int(row[1], 16)
    reject(f"packet {family}", core, {2: flip(x, address)})
    patch = flip(bytes.fromhex(row[3]), 1).hex()
    reject(f"coordinated {family}", core, {
        1: record(dump, row, row[:3] + [patch]),
        2: flip(x, address + 1), 3: flip(a, address + 1)})
for label, pattern, byte in [
        ("branch skip", "90740d90", 2), ("call return", "90448d909e000010", 4),
        ("shift", "48d3e090", 2), ("syscall repair", "4d89da90", 2),
        ("anchor displacement", "4c8d1d9090909090", 6)]:
    row = next(r for r in packets if r[3] == pattern)
    pos = int(row[1], 16) + byte
    reject(label, core, {2: flip(x, pos), 3: flip(a, pos)})
label = next(r for r in rows if r[0] == "label")
reject("label", core, {1: record(dump, label, label[:3] + ["fffffffffffffffc"])})
group = next(r for r in rows if r[0] == "group" and r[7])
reject("branch target", core, {1: record(dump, group, group[:7] + [["0000000000000000"]])})
reject("group length", core, {1: record(dump, group, group[:6] + [group[6]+4, group[7]])})
for typ in ("reg", "imm"):
    plan = next(r for r in rows if r[0] == "plan" and any(p[0] == typ for p in r[5]))
    changed = json.loads(json.dumps(plan))
    next(p for p in changed[5] if p[0] == typ)[1] += 1
    reject(f"ABI plan {typ}", core, {1: record(dump, plan, changed)})
reject("ELF machine", core, {3: flip(a, 18)})
reject("ELF RX extent", core, {2: flip(x, 152), 3: flip(a, 152)})
reject("non-machine byte", core, {3: flip(a, 1000)})
reject("lowering suffix", core, {1: dump + b"[]\n"})
reject("IR version", core, {0: ir.replace(b'"dcc-ir",1', b'"dcc-ir",2', 1)})
reject("IR spelling", core, {0: ir.replace(b'"i",0,', b'"i",00,', 1)})
reject("IR without LF", core, {0: ir[:-1]})
reject("IR unknown opcode", core, {0: ir.replace(b'"const"', b'"unknown"', 1)})
reject("IR changed value", core, {0: ir.replace(b'"00000001"', b'"00000002"', 1)})
pe = fixture("leaf", "leaf.exe")
x, a = (p.read_bytes() for p in pe[2:])
reject("PE machine", pe, {2: flip(x, 132)})
reject("PE section range", pe, {2: flip(x, 412), 3: flip(a, 412)})
reject("PE directory", pe, {2: flip(x, 312), 3: flip(a, 312)})
reject("PE padding", pe, {2: flip(x, 5000), 3: flip(a, 5000)})
reject("PE coordinated startup", pe, {2: flip(x, 4097), 3: flip(a, 4097)})
reject("missing packet", core, {1: dump.replace(
    (json.dumps(packets[0], separators=(",", ":")) + "\n").encode(), b"", 1)})
reject("invalid packet family", core, {1: record(
    dump, packets[0], packets[0][:2] + ["Z", packets[0][3]])})
reject("packet RVA", core, {1: record(
    dump, packets[0], ["packet", "0000000000000000", *packets[0][2:]])})
reject("truncated lower", core, {1: dump[:-1]})
reject("truncated ELF", core, {2: core[2].read_bytes()[:64]})


def little(data, off, size=8):
    return int.from_bytes(data[off:off + size], "little")


def coordinated(label, files, pos):
    x, a = (p.read_bytes() for p in files[2:])
    assert x[pos] == a[pos]
    reject(label, files, {2: flip(x, pos), 3: flip(a, pos)})


for name, file in [("aligned", "aligned"), ("aligned_dso", "libaligned_dso.so")]:
    elf = fixture(name, file)
    x = elf[2].read_bytes()
    sh = little(x, 40)
    header = sh + 64 * little(x, 62, 2)
    names = little(x, header + 24)
    coordinated(f"{name} .shstrtab length", elf, header + 32)
    coordinated(f"{name} .shstrtab content", elf, names + little(x, header, 4) + 1)
    for i, section in enumerate((".rodata", ".data", ".bss"), 2):
        coordinated(f"{name} {section} alignment", elf, sh + 64*i + 48)

offset = fixture("offset", "offset")
ir, dump, x, a = [p.read_bytes() for p in offset]
assert b'"local",0,0,"0000000000000007"' in ir
rows = [json.loads(line) for line in dump.splitlines()]
start = next(i for i, r in enumerate(rows) if r[:4] == ["group", 0, 0, 0])
end = next(i for i in range(start+1, len(rows)) if rows[i][0] != "packet")
mask = next(r for r in rows[start+1:end] if r[3] == "90b0c090")
pos = int(mask[1], 16) + 2
reject("large LOCAL mask", offset, {
    1: record(dump, mask, mask[:3] + ["90b0c190"]), 2: flip(x, pos), 3: flip(a, pos)})

imports = fixture("imports", "imports.exe")
x = imports[2].read_bytes()
directory = little(x, 272, 4)
desc = next(d for d in range(directory, directory + little(x, 276, 4), 20)
            if x.startswith(b"custom.dll\0", little(x, d + 12, 4)))
coordinated("custom DLL name", imports, little(x, desc + 12, 4))
coordinated("custom DLL lookup thunk", imports, little(x, desc, 4))
coordinated("custom DLL IAT thunk", imports, little(x, desc + 16, 4))
