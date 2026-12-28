# SPDX-License-Identifier: Apache-2.0
import hashlib
import os
import unicodedata as u
import urllib.request
from pathlib import Path

if u.unidata_version != "16.0.0":
    raise SystemExit("Unicode tables require Python with UCD 16.0.0")

flags = ["ALPHA", "UPPER", "LOWER", "DIGIT", "SPACE", "BLANK", "CONTROL", "PRINT"]


def alphabetic_property():
    name = "DerivedCoreProperties.txt"
    if "UCD_DIR" in os.environ:
        data = (Path(os.environ["UCD_DIR"]) / name).read_bytes()
    else:
        url = f"https://www.unicode.org/Public/{u.unidata_version}/ucd/{name}"
        with urllib.request.urlopen(url, timeout=30) as response:
            data = response.read()
    if hashlib.sha256(data).hexdigest() != "39d35161f2954497f69e08bdb9e701493f476a3d30222de20028feda36c1dabd":
        raise SystemExit(f"unexpected Unicode {u.unidata_version} {name} checksum")
    result = set()
    for line in data.decode().splitlines():
        fields = [f.strip() for f in line.partition("#")[0].split(";")]
        if len(fields) > 1 and fields[1] == "Alphabetic":
            span = [int(v, 16) for v in fields[0].split("..")]
            result.update(range(span[0], span[-1] + 1))
    return result


alphabetic = alphabetic_property()


def properties(c):
    cat = u.category(c)
    upper, lower = c.isupper(), c.islower()
    bits = (
        ord(c) in alphabetic,
        upper,
        lower,
        cat == "Nd",
        cat.startswith("Z") or c in "\t\n\v\f\r\x85",
        cat == "Zs" or c == "\t",
        cat == "Cc",
        cat[0] in "LMNPS" or cat == "Zs",
    )
    return sum(1 << i for i, flag in enumerate(bits) if flag)


def delta(c, mapped):
    return ord(mapped) - ord(c) if len(mapped) == 1 else 0


def simple_upper(c):
    upper = c.upper()
    # Greek letters with ypogegrammeni have a one-scalar titlecase form.
    return delta(c, upper if len(upper) == 1 else c.title())


def simple_lower(c):
    return delta(c, "i" if c == "\u0130" else c.lower())


def table(out, name, value):
    print(f"static const Range {name}[] = {{", file=out)
    previous = 0
    for cp in range(0x110000):
        current = value(chr(cp))
        if current != previous:
            print(f"    {{0x{cp:x}, {current}}},", file=out)
            previous = current
    print("};", file=out)


with Path("stdlib/src/unicode.h").open("w") as out:
    print("/* SPDX-License-Identifier: Apache-2.0 */", file=out)
    print(f"/* Unicode {u.unidata_version}. Each value holds up to the next range start. */", file=out)
    print("enum {", file=out)
    for i, name in enumerate(flags):
        print(f"    WC_{name} = {1 << i},", file=out)
    print("};", file=out)
    table(out, "classes", properties)
    table(out, "lowercase", simple_lower)
    table(out, "uppercase", simple_upper)
