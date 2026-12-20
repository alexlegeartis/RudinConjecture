#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
python3 -B - <<'PY'
from pathlib import Path
import sys
sys.path.insert(0, "tools")
from check_sources import forbidden, uncomment

files = [Path("StrongRudin.lean"), Path("tools/StrongAudit.lean"),
         *sorted(Path("StrongRudin").glob("*.lean"))]
for path in files:
    for n, line in enumerate(uncomment(path.read_text()).splitlines(), 1):
        if bad := forbidden.search(line):
            raise SystemExit(f"{path}:{n}: forbidden token {bad.group(0)}")
print(f"Checked {len(files)} additional sources for StrongRudin")
PY
lake --wfail build StrongRudin
audit="$(mktemp)"
trap 'rm -f "$audit"' EXIT
lake env lean tools/StrongAudit.lean | tee "$audit"
python3 - "$audit" <<'PY'
from pathlib import Path
import re
import sys

required = set(re.findall(r"^#print axioms (StrongRudin\.[\w.]+)$",
                          Path("tools/StrongAudit.lean").read_text(), re.M))
assert {"StrongRudin.strong_and_super_of_bounds", "StrongRudin.five_hit",
        "StrongRudin.minorEstimates_verified", "StrongRudin.determinant_from_threeColumnBound",
        "StrongRudin.strong_and_super_of_three_columns",
        "StrongRudin.strong_and_super_of_records_and_columns",
        "StrongRudin.threeColumnBound_verified", "StrongRudin.determinant_verified",
        "StrongRudin.Short.large_step_lower", "StrongRudin.Search.choices_ok",
        "StrongRudin.Sieve.pass", "StrongRudin.Quartet.Abscissa.exclude",
        "StrongRudin.Quartet.Abscissa.exclude_fifth",
        "StrongRudin.strong_and_super_of_windows_and_upper",
        "StrongRudin.strong_and_super_of_records_and_upper",
        "StrongRudin.upper_of_actual_five_windows",
        "StrongRudin.Archimedean.signed_initial_moment_bound",
        "StrongRudin.Archimedean.actual_five_archimedean",
        "StrongRudin.Archimedean.canonical_arch_mean",
        "StrongRudin.Short.five_window_archimedean",
        "StrongRudin.Archimedean.Lifts.atEmbedding_eq",
        "StrongRudin.Archimedean.Lifts.weightedMean_eq_window",
        "StrongRudin.localBounds_of_places",
        "StrongRudin.upper_of_three_local_estimates",
        "StrongRudin.strong_and_super_of_three_local_estimates",
        "StrongRudin.strong_and_super_of_records_and_three_local_estimates",
        "StrongRudin.RecordBlock.eightRecords_iff_exclusion",
        "StrongRudin.RecordBlock.Candidate.nine_prefix",
        "StrongRudin.RecordBlock.Candidate.exclude",
        "StrongRudin.FixedPivot.weighted_mean_eq",
        "StrongRudin.FixedPivot.gap", "StrongRudin.FixedPivot.record_cap",
        "StrongRudin.SmallCertificate.records",
        "StrongRudin.strong_and_super_of_fixed_pivot",
        "StrongRudin.strong_and_super_of_actual_five_windows",
        "StrongRudin.strong_and_super_of_records_and_five_windows"} <= required
allowed = {"propext", "Classical.choice", "Quot.sound"}
seen = set()
# Lean can wrap a long axiom list onto continuation lines.
report = Path(sys.argv[1]).read_text()
pattern = (r"^'(StrongRudin\.[\w.]+)' (?:depends on axioms: \[([^\]]*)\]"
           r"|does not depend on any axioms)$")
for match in re.finditer(pattern, report, re.M):
    name, entries = match.groups()
    seen.add(name)
    bad = {s.strip() for s in (entries or "").split(",") if s.strip()} - allowed
    if bad:
        raise SystemExit(f"{name}: unexpected axioms {sorted(bad)}")
if required - seen:
    raise SystemExit(f"Missing audits: {sorted(required - seen)}")
print(f"Checked {len(seen)} declarations. Only standard Lean axioms. Hypotheses remain explicit.")
PY
