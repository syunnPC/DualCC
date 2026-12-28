# SPDX-License-Identifier: Apache-2.0
import json
import sys
from pathlib import Path


def definitions(path):
    names = {}
    with path.open() as obj:
        for line in obj:
            row = json.loads(line)
            if row[0] == "name":
                names[row[1]] = bytes.fromhex(row[2]).decode()
            elif row[0] in ("fn", "global"):
                name = names[row[1]]
                if not name.startswith("."):
                    yield name, path.stem


def generate(paths):
    symbols = sorted(item for path in paths for item in definitions(Path(path)))
    for (name, first), (other, second) in zip(symbols, symbols[1:]):
        if name == other and (name, first, second) != ("__dualcc_crt_start", "args", "entry"):
            raise SystemExit(f"duplicate definition of {name} in {first} and {second}")
    rows = "".join(f'    {{"{name}", "{unit}"}},\n' for name, unit in symbols)
    return """/* SPDX-License-Identifier: Apache-2.0 */
/* Generated from DCC1 definitions by make libc-symbols. */
static const struct {
    const char *symbol, *unit;
} hosted_symbols[] = {
""" + rows + "};\n"


header = Path("src/libc.h")
result = generate(sys.argv[2:])
if sys.argv[1] == "--check":
    if header.read_text() != result:
        raise SystemExit("src/libc.h differs from the library definitions. Run make libc-symbols")
elif sys.argv[1] == "--write":
    header.write_text(result)
else:
    raise SystemExit("expected --check or --write")
