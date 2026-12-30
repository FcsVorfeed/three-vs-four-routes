"""Check the v1.0 distribution and run the finite Python tests."""

import argparse
import hashlib
import subprocess
import sys
from pathlib import Path


PAPER = Path(__file__).resolve().parent / "paper_ver1.0"
SUITES = ("collision", "paired", "space", "structure", "cuts", "switches", "width", "audit")


def check_files():
    lines = (PAPER / "SHA256SUMS.txt").read_text(encoding="utf-8-sig").splitlines()
    checked = set()
    for line in lines:
        digest, name = line.split("  ", 1)
        path = (PAPER / name).resolve()
        if not path.is_relative_to(PAPER) or path in checked:
            raise SystemExit(f"Invalid manifest entry: {name}")
        if not path.is_file() or hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Missing or modified file: {name}")
        checked.add(path)
    if not checked:
        raise SystemExit("Empty checksum manifest")
    print(f"Verified {len(checked)} files.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checksums-only", action="store_true", help="Skip the Python suites")
    args = parser.parse_args()
    check_files()
    if args.checksums_only:
        return
    if not __debug__:
        raise SystemExit("Run with assertions enabled. Remove -O and unset PYTHONOPTIMIZE.")
    for script in ["example.py", *(f"test_{name}.py" for name in SUITES)]:
        print(f"\nRunning {script}", flush=True)
        subprocess.run(
            [sys.executable, "-B", "-X", "utf8", str(PAPER / "核验" / script)],
            cwd=PAPER,
            check=True,
        )
    print(f"Example and all {len(SUITES)} Python suites passed.")


if __name__ == "__main__":
    main()
