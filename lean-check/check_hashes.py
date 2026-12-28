"""Checks that the Lean files are the ones that were built and checked."""

import hashlib
import pathlib
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent


def main():
    """Compares every Lean project file with the SHA-256 values in the logs.

    Returns:
        0 if every file is listed in a log and has the logged hash, else 1.
    """
    log = "".join((HERE / name).read_text(encoding="utf-8")
                  for name in ("chk.log", "controls.log"))
    expected = {name: digest for digest, name in
                re.findall(r"^([0-9a-f]{64})  ([A-Za-z]\S*)$", log, re.M)}
    present = {p.relative_to(ROOT).as_posix()
               for p in [*ROOT.glob("*.lean"), *ROOT.glob("Erdos573Pencil/*.lean")]}
    bad = sorted(present - set(expected))
    for name in bad:
        print(f"not in the logs: {name}")
    for name, digest in sorted(expected.items()):
        path = ROOT / name
        data = path.read_bytes().replace(b"\r\n", b"\n") if path.exists() else b""
        same = hashlib.sha256(data).hexdigest() == digest
        print(f"{'same' if same else 'DIFFERENT'}: {name}")
        if not same:
            bad.append(name)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
