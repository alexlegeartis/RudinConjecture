# Physical terminal 1912 under the historical first-offset-one parent

The first literal row of the pinned historical 288-row roster
`research/verification/sorted_signs/Archive90.lean` at 56c8b31 has
first offset 1 and last offset 1921. Its 20-position parent ending at
1905 and the 1921 and 2002 terminal choices really are square hits of
the progression with anchor 841 and step 120.

In contrast, the repair with last position 1912 cannot be genuine at
**any** anchor and positive step q at most 2^4000. It has this suffix:
```
430, 552, 596, 651, 738, 1140, 1190, 1267, 1387, 1541, 1673, 1688, 1905, 1912
```
Translate by -430 for the arithmetic proof. For each of 367 verified
primes (largest 8741) both normalized quadratic-character intersections,
including zero in both signs, are empty. Each prime thus divides q.
The exact pairwise-coprime product has 4007 bits and exceeds the cap.
No primitive or Short premise and no C++ bit is used to conclude this.

* `StrongRudin.Recorded1912.excluded_offsets`: checked arithmetic.
* `StrongRudin.Search.Tail1912.no_physical_extension_of_tag`: forward
  translate of the checked suffix among any actual square-hit list.
* `no_physical_1912_terminal`: the named terminal, with arbitrary suffix.
* `tag_at_exact_child`: at the fixed historical 20-parent, among
  1905 < d <= 2020, the tag fires exactly at d=1912.
* `two_actual_siblings` and `direct_criterion_parent_limit`: genuinely
  square controls and the exact reason this direct test cannot close
  the whole parent; every prime forced by that test already divides 120.

The read-only independent provenance diagnostic found no exclusions among
the 5985 quartets of the repaired path in the archived conservative
mask, and nine observed positives (six in the parent, three involving
1912). This is not an assertion about survival in the entire current
production table. `provenance.json` records the exact literal path and
positive keys; `verify_1912_provenance.py` validates the eight pinned old
inputs before reproducing that diagnostic. Those older files are not needed
for the mathematical proof or replay. This is not global tree coverage.

## Replay
In a writable extraction, `sha256sum -c REPLAY.SHA256`, then
`bash replay_tail1912.sh /absolute/path/to/lean` with Lean 4.33.1.
No external libraries. All four shared residue-mask modules are
unmodified; no prior replay chunks are required. The Python generator
regenerates the exact rows and makes an independent plain shift scan
for both signs for every retained prime. Lean runs serially with
19-second per-process cap, autoImplicit off and warnings as errors.
Not part of default CI.
