# Complete next layer and a physical Short exclusion at the first-offset-three parent

Dependency: the checked first-offset-three interval archive
`parent3-interval-replay.tar.xz`, SHA-256
`8a25fbb97a81c0f287374f623364124a1fbe16f7972fa89816494be796f8337b`.
Use its compiled modules on LEAN_PATH; this replay does not repeat its
318-case interval, 1,038-prime arithmetic, or any C++ search.

In the normalized stride-101 path, after the 15-hit parent ending 1197
the first next position is one of 1261, 1274, 1340, 1394, 1463, 1477.
For each such first next position, the second is exactly a strictly
later element of `[1261,1274,1340,1394,1463,1477,1548,1606]` in the
ordinary cap 16*101=1616. These are exactly 27 ordered pairs out of
1,487 syntactic choices. This statement uses the same progression
with q>0 and q<=2^4000 and actual parent hits; no table masks.
The path (1261,1477) has actual further square hits
1606, 1771, 1912 and 1928 at A=1, q=120.

There is a separate stronger obstruction when the ambient stock obeys
the ordinary Short quadratic span inequality. The inferred phase
q=120A means a translated parent must occur at shift 0 in a progression
with nonnegative base. After cancelling the actual square scale, its
roots are those of 1+120*n. Their residues modulo 30 are 1, 11, 19, 29.
A strictly increasing rank uses four labels per period, with
4*r - 30*rank(r) in {4,14,16,26}. For K>=18 ordered hits the root gap
D therefore satisfies 4*D >= 30*K - 52 >= 27*K. The square-index span then
cannot satisfy 8*n_last <= 8*n_first + 3*K*K, as that would imply
729*K*K <= 16*D*D <= 720*K*K. This is a same-stock arithmetic lemma;
it is not a general Path adapter or unconditional table/tag rule.
The existing project benchmark's span_quadratic provides this
weaker benchmark inequality at the usual Short boundary.

Key names in StrongRudin.Search.Parent3:
`exhaustive_next_layer`, `next_layer_counts`,
`archived_pair_is_real_and_extends`,
`normalized_no_quadratic_span`, `shift_zero_of_parent`,
`no_ambient_short_of_parent`.

Opt-in replay with Lean 4.33.1:
```
sha256sum -c REPLAY.SHA256
bash replay_parent3_next.sh /absolute/path/to/lean /absolute/compiled/parent3/archive
```
No default CI. The dependency must be compiled or otherwise present;
the replay does not rerun any older certificate itself.

`Parent3ContainedShort.lean` adds the cases $15\le K\le17$:
if the parent lies inside the Short hit range then its endpoints already
span 1197, but the benchmark permits at most 108. With that containment
and the checked root-rank estimate above, no stock of any size
$K\ge15$ can contain the parent. Once `Parent3ShortGap.olean` is built,
compile this extra file with both archive directories on `LEAN_PATH`.
The conversion from the final Mathlib `Short`/search witness to this
concrete stock statement is not asserted by this replay.
