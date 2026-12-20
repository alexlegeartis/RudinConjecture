# Strong and super-strong Rudin · proof crosswalk

[Seven-page paper](../../preprint/strong-rudin/strong-rudin.pdf) · [TeX](../../preprint/strong-rudin/strong-rudin.tex) · [Lean inputs](README.md#remaining-inputs) · [Computation record](../../research/verification/spectral.md) · [Axiom audit](../tools/StrongAudit.lean)

The numbers below refer to the displayed equations of the paper. Names are in `StrongRudin` unless qualified otherwise. The [ordinary square-root bound](../RudinABC/CROSSWALK.md) has a separate proof.

| Status | Meaning |
|---|---|
| **Kernel** | Lean proves the indicated statement with the hypotheses in its type. |
| **Table** | The kernel checks an equality for one supplied bit table. The table's arithmetic validity is a separate proposition. |
| **External** | The paper invokes a mathematical result outside this Lean development. |
| **Open** | A formal input or a step needed to prove it is still missing. Executable tests are listed separately. |

## §1 · The two conjectures

| Paper | Status | Lean statement and scope |
|---|---|---|
| Theorem 1, (S) and (SS) | **Kernel** | [`Claim`](Benchmark.lean) bounds the count by `bench N` for nonzero signed steps. [`SuperClaim`](Minimum.lean) characterizes equality at `Record N` for positive steps and squarefree gcd. [`strong_and_super_of_bounds`](Reduction.lean) proves their conjunction from six inputs. |
| Initial lengths through 52 | **External** | [González-Jiménez and Xarles, Theorem 1(S) and (SS)](https://arxiv.org/pdf/1301.5122) supply the two base cases in the paper. |
| Base cases in Lean | **Open** | [`Through52`](Benchmark.lean) and [`Unique52`](Minimum.lean) remain inputs. The eight record lengths are 8, 13, 16, 23, 27, 36, 41 and 52. |
| Reduction to those records | **Kernel** | [`eightRecords_iff`](EightRecords.lean) proves `EightRecords ↔ Through52 ∧ Unique52`. The threshold classifications themselves remain open. |
| (1) · benchmark positions | **Kernel** | [`root_identity`, `idx_strict`, `bench_lower`](Benchmark.lean) and [`index_iff`, `bench_le`, `record_iff`](Positions.lean). The paper counts hits from one, so $t_{j+1}$ is `idx j`. |
| (2) · common shortest counterexample | **Kernel** | [`from_short`, `make_short`, `primitive_of_record`](Minimum.lean) and [`span_bound`, `span_quadratic`](Benchmark.lean) give a primitive `Short` progression with endpoint hits and $N-1\le t_K$. [`Short.even`, `Short.eight`](Parity.lean) and [`shifted_gap`, `Short.ne24`](Positions.lean) give $8\mid q$ and $q\ne24$. |
| (3) · $3\log q<32\max(K,249)$ | **Kernel** | [`spectral_envelope`](Gap.lean) derives (3) from `Upper`. [`step_cap`](Gap.lean) gives the cutoff $2^{4000}$ in the finite range. |

## §§2–3 · From the spectral inequality to five hits

| Paper | Status | Lean statement and scope |
|---|---|---|
| §2, sources for (4) | **External** | OpenAI's [absolute spectral height inequality, Theorem 2.1, Lemma 2.4 and (3.11)](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf) and the [first-coefficient bounds, Lemma 4.1](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/paper.pdf) enter the argument on paper. |
| (4) · rational marks and a heavy target | **Kernel** | [`rational_mark_balance`, `rational_mark_zero`, `heavy_flag`](FlagBalance.lean) are scalar implications under the specified mass, height and contact bounds. |
| (4) · actual spectral estimate | **Open** | Specialize the metric and the order-two mark on $[1,9/5)$, prove the geometric hypotheses and apply the isolated-layer estimate. [`spectral()`](../../research/tests/check_spectral.py) checks constants including 0.710 and 0.729. |
| (5) · pivot and fourth roots | **Kernel** | [`pivot_identity`, `plucker`, `fourth_identity`](Local.lean) give the product identity after dividing by the square roots of the index differences, the relation on the three minors and the formula for $\phi(t)-1$. |
| (6) · odd-prime contribution | **Kernel** | [`odd_surplus`, `odd_charge`, `contact_mass`](Local.lean) check the scalar gain, the loss $17/40$ and the contact inequality under a width bound. |
| (6) and the inputs to (7) | **Open** | Prove the valuation estimates and the averages over signs, pivots, embeddings and fourth roots, including the dyadic and archimedean estimates. [`branch_audit()`](../../research/tests/check_spectral.py) tests the enumerated branch cases. |
| (7) · five-hit bound | **Kernel** | [`five_hit`](Local.lean) combines `spec`, `odd`, `dyadic`, `even`, `hv` and `arch`. Its arguments `V`, `L` and `M` stand for $\log V$, $\log L$ and $\log x_*$. |
| §3, averaging after (7) | **Kernel** | [`average_five`](Local.lean) combines the averaged inequalities, including the saving $\log(2^{15}/9)$, to give the constants 4.3 and 1.77. |
| Averaging over the actual $K-5$ windows | **Open** | [`Upper`](Reduction.lean) requires $0.021\log q/2\le$ [`windowRate K`](Gap.lean). It still needs the specialization above, gap multiplicities, Jensen's inequality and the telescoping bound for the roots. |

## §§4–5 · Signs and the determinant

| Paper | Status | Lean statement and scope |
|---|---|---|
| (8) pair bounds, (9) summation, (10) root bound and three heaviest columns | **Open** | Establish the pair bounds from signed prime powers, sum over the selected hits and prove $K\le8(s-1)$ with $s=\omega(q/4)$. [`check_step.py`](../../research/notes/check_step.py) checks the numerical comparisons. |
| §4, rank from the trace | **Kernel** | [`rank_from_trace`](TraceRank.lean), [`rank_from_projection`](ProjectionRank.lean), [`projection_for_family`, `rank_from_spanning`](SpanningRank.lean) and [`centered_entry`, `odd_sign_rank`](OddSignRank.lean) give the abstract rank argument under entry, weight and spanning hypotheses. |
| §5, odd polynomial | **Kernel** | [`sign_lift`](SignLift.lean) proves the integral congruence for the polynomial scaled by $1/8$ relative to the paper. |
| §5, nonzero minor and both bounds | **Open** | [`Determinant`](Reduction.lean) requires $K-11$ distinct odd primes, a nonzero integer and both logarithmic bounds. Instantiate the sign matrix, select the minor, prove divisibility and apply Hadamard's inequality. |
| §5, contradiction for every $K\ge249$ | **Kernel** | [`large_product`](Primes.lean) supplies the prime product bound. [`determinant_gap`](Determinant.lean) makes `divisibilityBound` and `hadamardBound` incompatible under (3). [`determinant()`](../../research/tests/check_spectral.py) separately checks the scalar comparisons. |

## §6 · The finite calculation

| Paper | Status | Lean statement and scope |
|---|---|---|
| Counting misses before hit $j$ | **Kernel** | [`span_small`, `span_middle`](Benchmark.lean) and [`prefix_window`, `small_window`, `window_of_short`](Window.lean) give the two windows. [`finite()`](../../research/tests/check_spectral.py) checks the endpoints and height caps. |
| Normalizing four offsets | **Kernel** | [`Search.affine`, `Search.reflection`](Search.lean) prove invariance of the primitive shape under translation, positive dilation and reflection. |
| The quartet curve and descent | **External** | The paper uses the square-class map with kernel $2E(\mathbb Q)$ and reduction of torsion as cited in §6. |
| Local symbol tests | **Kernel** | [`Quartet.Symbol.orthogonal`, `Quartet.Residues.unit_bits`, `odd_table`, `dyad_table`](LocalPairs.lean) check orthogonality assuming the symbol laws and the finite residue tables. |
| Integer heights | **Kernel** | [`Quartet.Addition.chords`, `tangent`, `cancellation`, `sum_bound`, `double_bound`](QuartetHeight.lean) prove coordinate identities and product bounds. [`Quartet.bit_add`, `bit_double`, `HeightLaw.multiplier`](Quartet.lean) turn the bounds into a multiplier inequality. |
| Halving and odd divisibility | **Kernel** | [`Quartet.odd_multiple`, `Quartet.Chart.candidates`](Quartet.lean) reduce to odd multipliers under explicit descent, primitivity, height and chart hypotheses. |
| Testing small multiples | **Kernel** | [`Anchor.recover`, `Anchor.fits`, `Anchor.necessary`, `Anchor.check_required`](Anchor.lean) prove recovery of the primitive ratio and necessity of the two-sided test up to $t_{248}=23002$. [`verify_anchor.py`](../../checks/verify_anchor.py) compares signed and dilated examples. |
| Arithmetic of a cleared bit | **Open** | Prove [`Arithmetic`](Reduction.lean) for each concrete table. This requires the actual curve, local symbol laws, descent and saturation, height data, modular sieve, and the link to each packed bit. The C++ tests are in [`quartet.hpp`](../../research/verification/quartet.hpp). |
| Exhaustion for arbitrary rows | **Kernel** | [`Search.check`, `Search.walk`](Checker.lean) implement the search. [`Search.bits_ok`, `Search.complete`, `Search.check_sound`](Search.lean) prove completeness and sound exclusion under the permitted-bit hypotheses. [`Certificate.exclude`](Reduction.lean) translates an actual window to zero. [`verify_search.py`](../../checks/verify_search.py) cross-checks the implementation. |

### What each search proves

In [`Certificate last stride`](Reduction.lean), `last` counts hits after the initial zero. The same rows must satisfy both `Search.check row stride last = true` and `Arithmetic last stride row`. The order of the two integer arguments changes between `Certificate` and `Search.check`.

| Range | Required input | Enumeration | Arithmetic |
|---|---|---|---|
| $13\le K\le21$ | `Certificate 8 12` · 9 hits, $m_i\le12i$, span 96, $H_0=4600$ | **Table** · `Search.small_pass` proves `Search.check table 12 8 = true` for the exported rows. | **Open** · `Arithmetic 8 12 table` |
| $22\le K\le248$ | `Certificate 20 101` · 21 hits, $m_i\le101i$, span 2020, $H_0=4274$ | **Open** · `Search.check row 101 20 = true`. [`rank_window.cpp`](../../research/verification/rank_window.cpp) runs the search with 69 additional shapes tested before enumeration. | **Open** · `Arithmetic 20 101 row` |

[`replay_small.sh`](../../checks/replay_small.sh) runs the [exporter](../../checks/export_small.cpp) and [generator](../../checks/small.py) to create a temporary Lean file. `Search.splitFirst` checks the split by first positive offset. `pass1` through `pass12` use `decide +kernel`. The resulting `Search.small_certificate` still takes the arithmetic hypothesis. These generated declarations are checked separately from the library audit.

### Reproduction

Follow the [Lean setup](../README.md) and [computation requirements](../../research/verification/spectral.md#reproduce). From the repository root run

```sh
bash lean/tools/verify-strong.sh
bash checks/replay_small.sh
make -C research check-spectral check-spectral-records THREADS=2
python3 checks/verify_search.py
python3 checks/verify_anchor.py
```

The [full C++ replay](../../research/verification/spectral.md#reproduce) also runs the large window. Its counters are evidence for the computer-assisted calculation. A proof of `Arithmetic` is still required for each table.
