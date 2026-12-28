# SPDX-License-Identifier: Apache-2.0
import struct
import sys
from pathlib import Path


def inspect(path):
    data = Path(path).read_bytes()
    start, = struct.unpack_from("<Q", data, 40)
    stride, count, index = struct.unpack_from("<HHH", data, 58)
    entries = [struct.unpack_from("<IIQQQQIIQQ", data, start + stride*i) for i in range(count)]
    offset, size = entries[index][4:6]
    strings = data[offset:offset + size]
    assert start == (offset + size + 7) & ~7
    assert start + stride * count == len(data)
    names = [strings[row[0]:].split(b"\0", 1)[0] for row in entries]
    assert strings == b"\0".join(names) + b"\0" and names[index] == b".shstrtab"
    sections = dict(zip(names, entries))
    for key, align in [(b".text", 4), (b".rodata", 256), (b".data", 4096), (b".bss", 65536)]:
        row = sections[key]
        assert row[8] == align and row[3] % align == 0 and row[4] % align == 0
    if b".dynsym" in sections:
        offset, size = sections[b".dynsym"][4:6]
        for i in range(offset + 24, offset + size, 24):
            _, _, _, section, value, length = struct.unpack_from("<IBBHQQ", data, i)
            row = entries[section]
            assert row[3] <= value and value + length <= row[3] + row[5]


for image in sys.argv[1:]:
    inspect(image)
