"""Populate the exact transitive OpenAI source modules needed for the abc theorem."""
import concurrent.futures
import pathlib
import re
import subprocess
import sys

PIN = "0a7d702ba75db81ba09de7600adeefcd637588c1"
ROOT = pathlib.Path(sys.argv[1])
IMPORT = re.compile(r"(?m)^[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+([A-Za-z0-9._]+)")
pending = {"OAI.NumberTheory.ABC.Main"}
complete = set()
external = set()

def fetch(module):
    p = ROOT.joinpath(*module.split(".")).with_suffix(".lean")
    if not p.exists():
        p.parent.mkdir(parents=True, exist_ok=True)
        url = f"https://raw.githubusercontent.com/openai/math/{PIN}/lean/{p.relative_to(ROOT)}"
        buf = subprocess.check_output(["curl", "-fsSL", "--retry", "4", "--max-time", "50", url])
        if not buf:
            raise RuntimeError(f"Empty source: {module}")
        p.write_bytes(buf)
    return IMPORT.findall(p.read_text(encoding="utf-8"))

with concurrent.futures.ThreadPoolExecutor(12) as pool:
    while pending:
        batch = sorted(pending)
        complete.update(batch)
        pending = set()
        for imports in pool.map(fetch, batch):
            for name in imports:
                if name.startswith("OAI."):
                    if name not in complete:
                        pending.add(name)
                else:
                    external.add(name)
        print(f"Fetched {len(complete)} abc modules", flush=True)

(ROOT / "abc-imports.txt").write_text("\n".join(sorted(external)) + "\n")
