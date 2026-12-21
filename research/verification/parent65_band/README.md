# A three-child physical arithmetic cut at first offset 65

The 16-position parent is
`[0,65,72,111,147,268,287,406,527,814,846,923,1136,1199,1398,1496]`.
It is the prefix of row index 252 in the historical
`research/verification/sorted_signs/Archive90.lean` at 276a874.
That row's choice 1539 and all its positions are actual square hits of
the progression with anchor 2809 and step 120.

In contrast, no progression with a positive step q at most 2^4000 can
have square hits at the parent and **any** of 1536, 1537, or 1538, at any
anchor. Hence all physical continuations of those three 17-hit lists
are eliminated before the four final archived positions. The translated
tag is usable anywhere the requisite hits already occur. Within the
named parent and search window, it fires exactly at those three next
choices. The result does not exclude the whole parent or the true
sibling 1539, does not set a quartet bit, and is not tree completeness.

## Shared-prefix residue check
For each prime we recompute its square bit mask once and verify the two
common prefix intersection masks. The identity `overlap_append` then
reduces each terminal test to one rotation per sign and a zero check.
Both classes include zero. If both intersections are empty, the prime
divides the step q. The selected primes differ by column: 369, 369 and
366 factors, with coprime products of 4012, 4010 and 4003 bits
respectively. Reusing a common mask where the same prime occurs in
several columns means only 561 prime masks are checked for the 1104
column memberships. The largest prime is 9433. The Lean arithmetic
checks all masks, coprimality and exact integer thresholds. The optional
Python emitter independently checks both signs with a direct scan for
every selected prime/choice pair.

* `StrongRudin.Recorded65.cut_band`: physical arithmetic.
* `StrongRudin.Search.Parent65.no_physical_parent65_band`: all actual
  continuations of the three specified 17-hit children.
* `tag_at_exact_choice`: no effect on other choices at this parent.
* `control_archived_positive` and `no_direct_parent_product`: true
  1539 control; any prime forced at the parent already divides 120.

The read-only `provenance.json` describes a 21-hit repair for each
choice, none barred by the frozen conservative recorded mask. Each
repair passes all 5985 quartet checks against that mask; observed old
positive checks involving the substituted choice are 1, 1 and 0,
respectively. That observation is not truth of the current production
rows and is independent of the mathematical certificate. The optional
provenance script needs eight earlier inputs, identified by hashes in
its source; none is needed for Lean replay.

## Standalone replay
After extraction, run `sha256sum -c REPLAY.SHA256` then
`bash replay_parent65.sh /absolute/path/to/lean` with Lean 4.33.1.
All shared generic imports are included; no prior numerical residue
chunks are required. Strict serial Lean, 19-second cap per process.
No C++ and no default CI.
