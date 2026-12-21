# Shared slope-101 Short exclusion for a new step-840 family

Pinned historical Archive90.lean rows 29 and 145 (zero-based) have
distinct first offsets 2 and 19. Their first 18 hits contain a common
16-position core with relative shifts 2 and 0, respectively:
```
[0,19,143,155,188,261,364,372,493,583,732,869,1265,1350,1443,1496]
```
Both complete archived paths are genuine square-hit controls with step
840, bases 2809 and 4489. This is not their assertion as a present
production row or as a Short record.

The shared local phase theorem forces **840B=4489q** for the actual
core anchor value B and positive step q<=2^4000. Exactly 1,049 checked
singleton rows (maximum prime 9631) give a coprime 12041-bit product
against the upper bound 2^12032 on the step times the absolute
difference. The exact modular proof accepts both square signs and
zero in both.

Since 4489=67²=289+840*5, the generic unit-denominator transport gives
q=840*k² and A=(289+840*(5-s))*k², s<=5, k>0 in a progression whose
core starts at shift s. At the two relative shifts those are precisely
A=2809*k² and A=4489*k². The final theorem applies to either parent
at an arbitrary additional translation, under an actual Short span.

## Reusable all-unit rank gate
All six unit square phases at 840 are 1,121,169,289,361,529, each with
eight ordered roots per period 210. For a root r and its rank J the
exact bound is 0<=8r+92-210J<=394. For K ordered normalized hits, the
root gap D satisfies 8D>=210K-604>=144K for K>=10. Hence the squared root
gap exceeds 315K², which is the upper bound from the weak Short
quadratic span at step 840. This uses unit residues only. It is stronger
than the previous phase-121-only gap result. The local CRT may be
reused at denominators <=1024 and positive initial gaps <=2020;
the unit transport itself is denominator-generic.

The verified same-stock Short exclusion is conditional on
8*n_last <= 8*n_first + 3*K² and ordered actual ambient hits. It is
not a bare physical-hit tag, corpus coverage, or a quartet row change.

The read-only bounded archive diagnostic shows fixed primitive witnesses
for the 288 literal rows: 255 at step 120, 32 of the residual at step
840, and one (row 89) at step 24 / base 361. These are witnesses,
not uniqueness claims. The same diagnostic finds only rows 29/145
containing this exact core among that pinned literal archive.

## Opt-in replay
Extract, then `sha256sum -c REPLAY.SHA256` and
`bash replay_q840.sh /absolute/path/to/lean` (Lean 4.33.1).
The small earlier generic mask and square-scale files are included;
no earlier numerical residue rows, C++, traversal, or default CI.
