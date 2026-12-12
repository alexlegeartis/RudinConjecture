"""Reproduce the structural certificates without writing into the source tree."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

SOURCE = Path(__file__).resolve().parents[1] / "structure"
# Generate the Boolean witnesses before checking them by independent elimination.
PROGRAMS = (
    "crt/lattice_optimizer.py",
    "crt/verify_boolean_arc.py",
    "crt/verify_four_root_family.py",
    "determinant/verify_lattice_mapping.py",
    "determinant/check_identities.py",
    "determinant/audit_boolean_and_four_root.py",
)


def payload(path):
    data = json.loads(path.read_text(encoding="utf-8"))
    if path.name == "lattice_optimizer_exact.json":
        data.pop("wall_seconds", None)
    return data


def main():
    if not __debug__:
        raise SystemExit("Run Python without optimization. These checks use assertions.")
    with tempfile.TemporaryDirectory() as work:
        root = Path(work)
        for folder in ("crt", "determinant"):
            shutil.copytree(SOURCE / folder, root / folder,
                            ignore=shutil.ignore_patterns("*.json", "__pycache__"))
        for program in PROGRAMS:
            run = subprocess.run([sys.executable, "-B", str(root / program)],
                                 cwd=root, stdout=subprocess.PIPE, text=True)
            if run.returncode:
                raise SystemExit(f"{program} failed.\n{run.stdout}")
            print(f"Passed {program}")
        expected = {p.relative_to(SOURCE) for p in SOURCE.glob("*/*.json")}
        generated = {p.relative_to(root) for p in root.glob("*/*.json")}
        assert len(expected) == 5 and expected == generated, expected ^ generated
        for path in sorted(expected):
            assert payload(root / path) == payload(SOURCE / path), path
        print("All five certificates reproduced. Only elapsed time is ignored.")


if __name__ == "__main__":
    main()
