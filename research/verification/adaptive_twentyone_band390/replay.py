"""Verify recorded Boolean evidence and write the exact opt-in Lean fixture."""
import base64
import gzip
import hashlib
import lzma
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def packed(name, raw_size, digest):
    raw = lzma.decompress((HERE / name).read_bytes())
    if len(raw) != raw_size or hashlib.sha256(raw).hexdigest() != digest:
        raise ValueError(f"Invalid tape: {name}")
    return base64.b64encode(gzip.compress(raw, compresslevel=9, mtime=0))


def run(name, *args, lines):
    return subprocess.run(
        [sys.executable, str(HERE / name), *args], input=b"\n".join(lines) + b"\n",
        capture_output=True, check=True,
    ).stdout


def main(output):
    prior = [
        (HERE.parent / label / "oracle.json.gz.b64").read_bytes().strip()
        for label in ("adaptive_twentyone", "adaptive_twentyone_neighbors", "adaptive_twentyone_lower")
    ]
    first = packed("first.json.xz", 395991, "3639f1520b8338f275d7d8b3f51965e910679b9121af72c5dc6649fc29d60203")
    tail = packed("tail392.json.xz", 271341, "4468b370f499f66a4074fd6bd56676309cba474cde68f7103f7edc0168719153")
    receipt, merged = run("verify.py", "first", lines=[*prior, first]).splitlines()
    tag, digest = receipt.split()[0], receipt.split()[-1]
    if tag != b"FIRST" or not merged.startswith(b"MERGE "):
        raise ValueError("Unexpected validation receipt")
    print(receipt.decode())
    print(run("verify.py", "tail", digest.decode(), lines=[merged.split()[1], tail]).decode().strip())
    mask_receipt, packet = run("masks.py", lines=[first, tail]).splitlines()
    print(mask_receipt.decode())
    lean_source = run("generate.py", lines=[packet])
    if hashlib.sha256(lean_source).hexdigest() != "17e2235dddd68666acf0b681e46d46998909bed7e379d46aa60792462fb2a799":
        raise ValueError("Unexpected Lean fixture bytes")
    Path(output).write_bytes(lean_source)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: python3 replay.py OUTPUT.lean")
    main(sys.argv[1])
