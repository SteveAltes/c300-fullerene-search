#!/usr/bin/env python3
"""Check the original C300 supplement and unpack only missing data files.

Research direction: Steve Altes and Remy Altes.
Reproducibility tools: Perplexity Computer.
"""
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from zipfile import ZipFile

BASE = Path(__file__).resolve().parent
PACKAGE = BASE / "C300-Fullerene-Search.zip"
EXPECTED = "306fcae0f47431357426c0edc25c368982420f23266591d4b607b52fd4b0ec12"
PREFIX = "C300-Fullerene-Search/"
COPIES = {
    "results/cages.g6": "cages.g6",
    "results/checks/kernel.log": "kernel.log",
    "results/search/overview.json": "overview.json",
    "results/search/histogram.csv": "histogram.csv",
}


def check(condition, message):
    if not condition:
        raise SystemExit(message)


def main():
    package = PACKAGE.read_bytes()
    check(sha256(package).hexdigest() == EXPECTED, "Unexpected archive SHA-256.")
    pending = []
    verified = 0
    with ZipFile(BytesIO(package)) as z:
        lines = z.read(PREFIX + "SHA256SUMS").decode("utf-8").splitlines()
        index = {name: h for h, name in (line.split("  ", 1) for line in lines)}
        check(len(index) == len(lines) == 298, "Incorrect archive manifest.")
        check(sorted(z.namelist()) == sorted(PREFIX + n for n in [*index, "SHA256SUMS"]),
              "Archive inventory differs from the manifest.")
        for name, h in index.items():
            raw = z.read(PREFIX + name)
            check(sha256(raw).hexdigest() == h, f"Invalid checksum inside ZIP: {name}")
            if name in COPIES or name.endswith((".v", ".cpp", ".tex", ".py")):
                copy = BASE / COPIES.get(name, name)
                check(copy.read_bytes() == raw, f"File differs from archive: {copy.name}")
            if not name.startswith(("samples/", "results/")):
                continue
            path = BASE / name
            check(path.resolve() == path and path.is_relative_to(BASE),
                  f"Refusing a redirected output path: {name}")
            if path.exists():
                check(path.is_file() and path.read_bytes() == raw,
                      f"Local data differs, not overwriting: {name}")
            else:
                pending.append((path, raw))
            verified += 1
    # Finish every comparison before creating files. Never replace local edits.
    for path, raw in pending:
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as f:
            f.write(raw)
    print(f"Verified {len(index)} archived files and the matching source and data copies.")
    print(f"Data ready: {verified} files, {len(pending)} newly extracted.")


if __name__ == "__main__":
    main()
