# Strong and super-strong Rudin · proof crosswalk

[Seven-page paper](../../preprint/strong-rudin/strong-rudin.pdf) · [TeX](../../preprint/strong-rudin/strong-rudin.tex) · [Lean inputs](README.md#remaining-inputs) · [Computation record](../../research/verification/spectral.md) · [Axiom audit](../tools/StrongAudit.lean)

The numbers below refer to the displayed equations of the paper. Names are in `StrongRudin` unless qualified otherwise. The [ordinary square-root bound](../RudinABC/CROSSWALK.md) has a separate proof.

| Status | Meaning |
|---|---|
| **Kernel** | Lean proves the indicated statement with the hypotheses in its type. |
| **Table** | The kernel checks an equality for one supplied bit table. The table's arithmetic validity is a separate proposition. |
| **External** | The paper invokes a mathematical result outside this Lean development. |
| **Open** | A formal input or a step needed to prove it is still missing. Executable tests are listed separately. |

The [local-input theorem `strong_and_super_of_three_local_estimates`](Main.lean) takes `Through52`, `Unique52`, `Certificate 8 12`, `Certificate 20 101` and `ThreeLocalEstimates`. [`strong_and_super_of_records_and_three_local_estimates`](Main.lean) combines the first two as `EightRecords`. The [earlier interfaces accepting `ActualFiveWindowEstimates` or `Upper`](Main.lean) and the [six-input reduction](Reduction.lean) remain available.

## §1 · The two conjectures

| Paper | Status | Lean statement and scope |
|---|---|---|
| Theorem 1, (S) and (SS) | **Kernel** | [`Claim`](Benchmark.lean) bounds the count by `bench N` for nonzero signed steps. [`SuperClaim`](Minimum.lean) characterizes equality at `Record N` for positive steps and squarefree gcd. The [current reduction](Main.lean) supplies `Determinant` internally. |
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
| §3, initial second moment at infinity | **Kernel** | [`Archimedean.initialPhase_exact_expectation`, `Archimedean.actual_initial_pivot_moment_bound`, `Archimedean.signed_initial_moment_bound`](Archimedean.lean) average over all $5!$ labelings and $16$ sign choices. They prove $\mathbb E\lVert C\rVert_\infty^2\le(12\sqrt 3/5)L^2 x_*^4$. |
| §3, finite complex mean | **Kernel** | [`Archimedean.log_two_step_mean`, `Archimedean.actual_five_archimedean`, `Archimedean.canonical_arch_mean`, `Short.five_window_archimedean`](Archimedean.lean) give the bound in `arch` for `fiveWindowArchimedeanMean q a n` after both fourth-root steps. The last theorem applies to any five strictly increasing positive positions in a `Short` progression, in particular to five hits. |
| §3, choices of roots | **Kernel** | [`Archimedean.liftMean_eq`, `Archimedean.twoLifts_phase`, `Archimedean.signedMean_eq`](WeightedArchimedean.lean) remove the choice of fourth roots and absorb changes of square roots into a permutation of the signs. The norm is invariant under a common phase. |
| §3, averaging at infinity | **Kernel** | [`Archimedean.Lifts.atEmbedding_eq`, `Archimedean.Lifts.weightedMean_eq_window`](WeightedArchimedean.lean) identify the two-step average at each complex embedding, and hence its weighted mean, with the canonical value $A$. The field, roots satisfying their power equations, embeddings and natural weights of positive total are parameters. |
| (7) · exact Vandermonde product | **Kernel** | [`windowProductNat_eq`, `windowProductNat_pos`](ActualWindowUpper.lean) identify the positive integer product of all ten absolute differences with the product of the list [`windowV`](VandermondeAverage.lean). |
| (7) · parity and the odd part | **Kernel** | [`five_hit_product_dvd`, `five_hit_log_odd_complement_le`](DyadicVandermonde.lean) prove $32\mid V$ and $\log V_o\le\log V-5\log 2$ for positive $V$. This supplies the parity input of [`five_hit`](Local.lean). The local dyadic estimate below is separate. |
| (7) · a single window | **Kernel** | [`Short.five_window_to_local`, `Short.log_q_half_le_logRoot`](ActualWindowUpper.lean) combine the four local inequalities with positivity and parity, then use $X\ge(\log q)/2$ for positive hit positions. |
| All $K-5$ windows | **Kernel** | [`Short.window_positions`](ShortWindowAverages.lean) uses the ordered square indices after dropping the hit at zero. The first $K-1$ remaining entries supply exactly the windows starting at $i=0,\ldots,K-6$ in this new indexing. |
| Distances and Jensen | **Kernel** | [`shift_sum_le_total`, `sum_log_le_of_average_le`](WindowAveraging.lean) and [`offset_log_positions_le`](VandermondeAverage.lean) bound the mean log distance at lag $j$ by $\log(jU/4)$ for $1\le j\le4$, where $U=3K^2/(2(K-5))$. The logarithm bound follows by summing its tangent inequality. |
| Mean of $\log V$ | **Kernel** | [`log_windowV`, `sum_windowLogV_upper`](VandermondeAverage.lean) use the four multiplicities $4,3,2,1$. [`Numeric.jensen_log_four_terms`, `Numeric.jensen_log_gt_819`](NumericJensen.lean) prove the saving $\log(2^{15}/9)>8.19$. |
| Log-root increments | **Kernel** | [`consecutive_differences_telescope`, `total_positions_window_increment_le`](WindowAveraging.lean) bound the sum of $\log x_*-X$ by twice the endpoint difference of log roots. [`Short.root_window_endpoints`](ShortWindowAverages.lean) bounds this by $\log(3K^2/8)$. |
| §3, global inequality | **Kernel** | [`averaged_window_bound`](VandermondeAverage.lean) and [`Short.upper_from_local_windows`](ShortWindowAverages.lean) yield $0.021\log q/2\le$ [`windowRate K`](Gap.lean). [`upper_of_actual_five_windows`](ActualWindowUpper.lean) proves `ActualFiveWindowEstimates → Upper`. [`actual_five_windows_of_three`, `upper_of_three_local_estimates`](WeightedArchimedean.lean) supply `arch` and prove `ThreeLocalEstimates → Upper`. |

<a id="the-four-open-local-inequalities"></a>

### The three open local inequalities

[`ThreeLocalEstimates`](WeightedArchimedean.lean) quantifies over every `Short` progression with $8\mid q$ and every strictly increasing list of five positive hit positions in it. For each such list, [`LocalBounds`](WeightedArchimedean.lean) asks for **one common pair** $B,G$. The value of $A$ is fixed to [`fiveWindowArchimedeanMean q a n`](Archimedean.lean). Write $X$ for the mean log root, $M=\log x_*$, $V$ for the integer Vandermonde product, $V_o$ for its odd part and $L$ for the span.

| Term | Status | Inequality |
|---|---|---|
| `spec` | **Open** | $G+B+X+\log(V_o)/20\le 2A-0.7$ |
| `odd` | **Open** | $0.021(X-\log(V)/5)-(17/40)\log(V_o)\le G$ |
| `dyadic` | **Open** | $-(17/4)\log 2\le B$ |
| `arch` | [**Kernel**](Archimedean.lean) | $A\le(2M+\log L+0.72)/4+(3/2)\cdot1.19$ |

[`localBounds_of_places`](WeightedArchimedean.lean) transfers a proof using the weighted term to the canonical one. The spectral specialization still has to construct the number field and its places and prove the inequality for these data. The coordinate-product means at two and infinity and the finite-place estimates also remain to be formalized. [`branch_audit()`](../../research/tests/check_spectral.py) tests enumerated cases. [`Upper`](Reduction.lean) remains conditional.

## §§4–5 · Signs and the determinant

Write $Q=q/4$, $s=\omega(Q)$ and $Y=3K^2/8$. **Lean checks the entire determinant argument.** [`threeColumnBound_verified` and `determinant_verified`](ThreeColumn.lean) prove the corresponding propositions without further inputs. [`Short.large_step_lower`](Main.lean) gives $32K\le3\log q$ for every `Short` progression with $K\ge249$. Contradicting this bound still requires the spectral estimate `Upper` from §3.

| Paper | Status | Lean statement and scope |
|---|---|---|
| §4, extracting roots and signs | **Kernel** | [`Short.root_data`, `RootData.signed`, `RootData.same_dvd`, `RootData.opposite_dvd`](RootSigns.lean) construct signed congruences at prime powers, including the extra factor of two. |
| (8) · pair bounds | **Kernel** | [`RootData.gram_split`, `RootData.pair_bounds`, `RootData.centered`](SignGram.lean) prove both off-diagonal bounds and the centered estimate. |
| (9) · summing over selected hits | **Kernel** | [`RootData.gram_sq_sum`, `RootData.aligned_weight_lower`, `RootData.aligned_pair_log_budget`](ThreeColumn.lean) express the sum as weighted squares and bound the contribution of aligned signs using (8). |
| (10) · root bound used in §5 | **Kernel** | For all $K$ hits, [`RootData.root_le_envelope`, `RootData.log_rootEnvelope_le`](MinorUpper.lean) give $\log x_i\le\log Y+K\log q/(2(K-1))$. Lean obtains the required bound directly from the Gram matrix on this set. |
| §4, excluding $s\le7$ | **Kernel** | [`RootData.all_sign_packing`, `RootData.all_sign_cap`, `RootData.eight_le_primeFactors`](ThreeColumn.lean) use the spacing of roots that agree in all signs to prove $s\ge8$. |
| §4, span of the last $B$ roots | **Kernel** | [`Short.actual_root_data`, `RootData.actual_index_lower`, `RootData.actual_tail_interval`](ThreeColumn.lean) use minimality on the actual ordered hits. For $2\le B\le K$ the normalized roots in the tail fit in an interval of length $B\sqrt{3/8}$. |
| §4, selecting three columns | **Kernel** | [`RootData.heaviest_three`, `Numeric.ordered_prime_floor`, `Numeric.three_largest_weight_lower`](ThreeColumn.lean) bound the total weight of the three heaviest columns. If $K>8(s-1)$, [`RootData.last_three_aligned`](ThreeColumn.lean) selects $s$ roots among the last $8s-7$ that agree in all three. |
| §4, contradiction for the selected roots | **Kernel** | [`ordered_pair_span`, `log_budget_of_span`, `RootData.three_aligned_span_budget`](ThreeColumn.lean) bound the log distances in (9). [`RootData.three_column_of_tail`](ThreeColumn.lean) uses the weight lower bound to deduce $K\le8(s-1)$. [`check_step.py`](../../research/notes/check_step.py) independently checks numerical comparisons. |
| §4, passing the bound to the rank argument | **Kernel** | [`threeColumnBound_verified`](ThreeColumn.lean) transfers the bound via $q=4Q$ to any `RootData` for this progression. Only $Q$ is transferred. The [`ThreeColumnBound`](MinorReduction.lean) interface needs just $K\le8s$. |
| §4, rank from the trace | **Kernel** | [`rank_from_trace`](TraceRank.lean), [`rank_from_projection`](ProjectionRank.lean), [`projection_for_family`, `rank_from_spanning`](SpanningRank.lean) and [`odd_sign_rank`](OddSignRank.lean) give the abstract rank argument. |
| §4, applying the rank bound | **Kernel** | [`prime_weight`](PrimeWeight.lean) gives $s\log s\le\log Q$ for $s\ge32$. Combining this with the pair bounds and $K\le8s$, [`RootData.spanning_bound`, `RootData.independent_signs`](SignDimension.lean) give odd sign rank at least $K-5$. |
| §5, selecting the minor | **Kernel** | [`RootData.poly_independent`, `RootData.minor_columns`](MinorColumns.lean) extend the six weighted Vandermonde columns by $K-11$ odd sign columns. [`nonzero_restriction`, `RootData.minor_order`, `RootData.nonzero_minor`](NonzeroMinor.lean) select $K-5$ distinct hits with nonzero integral determinant using the bound proved in §4. The stored matrix is transposed. |
| §5, odd polynomial | **Kernel** | [`sign_lift`](SignLift.lean) and [`RootData.lifted`](RootSigns.lean) give the congruence for the polynomial scaled by $1/8$ relative to the paper. |
| §5, lower bound | **Kernel** | [`RootData.minor_prime_power_dvd`, `RootData.minor_two_power_dvd`, `RootData.minor_full_factor_dvd`, `RootData.minor_divisibility_lower`](MinorLower.lean) combine $2^{K-12}$ with the sixth powers of the selected prime powers and take logarithms for a nonzero minor. |
| §5, upper bound | **Kernel** | [`MinorUpper.hadamard_sq`, `RootData.minor_hadamard_upper`](MinorUpper.lean) prove the squared Hadamard inequality and use the full-set root estimate to bound the selected determinant. |
| §5, combining the estimates | **Kernel** | [`minorEstimates_verified`](MinorEstimates.lean) proves `MinorEstimates`. By [`determinant_of_minor_estimates`](MinorReduction.lean), [`determinant_from_threeColumnBound`](MinorEstimates.lean) proves `ThreeColumnBound → Determinant`. [`determinant_verified`](ThreeColumn.lean) applies it to the proved three-column bound. |
| §5, contradiction for every $K\ge249$ | **Kernel** | [`large_product`](Primes.lean) supplies the prime product bound. [`determinant_gap`](Determinant.lean) makes `divisibilityBound` and `hadamardBound` incompatible under (3). [`determinant()`](../../research/tests/check_spectral.py) separately checks the scalar comparisons. |

At $K=249$ the minor has order 244 with six polynomial columns and 238 odd sign columns. The power of two in its divisor is $2^{237}$.

## §6 · The finite calculation

| Paper | Status | Lean statement and scope |
|---|---|---|
| Counting misses before hit $j$ | **Kernel** | [`span_small`, `span_middle`](Benchmark.lean) and [`prefix_window`, `small_window`, `window_of_short`](Window.lean) give the two windows. [`finite()`](../../research/tests/check_spectral.py) checks the endpoints and height caps. |
| Normalizing four offsets | **Kernel** | [`Search.affine`, `Search.reflection`](Search.lean) prove invariance of the primitive shape under translation, positive dilation and reflection. |
| The quartet curve and descent | **External** | The paper uses the square-class map with kernel $2E(\mathbb Q)$ and reduction of torsion as cited in §6. |
| Local symbol tests | **Kernel** | [`Quartet.Symbol.orthogonal`, `Quartet.Residues.unit_bits`, `odd_table`, `dyad_table`](LocalPairs.lean) check orthogonality assuming the symbol laws and the finite residue tables. |
| Integer heights | **Kernel** | [`Quartet.Addition.chords`, `tangent`, `cancellation`, `sum_bound`, `double_bound`](QuartetHeight.lean) prove coordinate identities and product bounds. [`Quartet.bit_add`, `bit_double`, `HeightLaw.multiplier`](Quartet.lean) turn the bounds into a multiplier inequality. |
| Halving and odd divisibility | **Kernel** | [`Quartet.odd_multiple`, `Quartet.Chart.candidates`](Quartet.lean) reduce to odd multipliers under explicit descent, primitivity, height and chart hypotheses. |
| Abscissae of multiples | **Kernel** | [`Quartet.Abscissa.map_value`, `represents`, `ratio`](Abscissa.lean) prove compatibility with reduction and derive the integral slope equation from `Law` and the proposed rational slope. `Law` states the initial value and the two identities for $R$ on the actual multiples. |
| Modular sieve | **Kernel** | [`Sieve.squares_has`, `accepts_hit`, `pass`](Sieve.lean) retain all hits in either orientation for matching residues. [`Quartet.Abscissa.valid_matches`, `exclude`](Abscissa.lean) check the residue equations and rule out a multiple when too few offsets survive. |
| Example with four moduli | **Kernel** | [`Quartet.Abscissa.exclude_fifth`](Abscissa.lean) proves $Q(97;q,a)\le8$ under the stated hypotheses for $(0,1,2,11)$, dilation one and $m=5$. The other multiples and dilations require their own checks. |
| Testing small multiples | **Kernel** | [`Anchor.recover`, `Anchor.fits`, `Anchor.necessary`, `Anchor.check_required`](Anchor.lean) prove recovery of the primitive ratio and necessity of the two-sided test up to $t_{248}=23002$. [`verify_anchor.py`](../../checks/verify_anchor.py) compares signed and dilated examples. |
| Arithmetic of a cleared bit | **Open** | Prove [`Arithmetic`](Reduction.lean) for each concrete table. Instantiate the local symbol laws, descent, saturation, height data and `Abscissa.Law` on the curve. Certify the tested multiples and dilations and link their exclusions to the packed rows. The C++ tests are in [`quartet.hpp`](../../research/verification/quartet.hpp). |
| Exhaustion for arbitrary rows | **Kernel** | [`Search.check`, `Search.walk`](Checker.lean) implement the search. [`Search.choices_ok`](Search.lean) justifies bounding the next choice by placing the remaining hits from right to left. [`Search.bits_ok`, `Search.complete`, `Search.check_sound`](Search.lean) prove completeness and sound exclusion under the permitted-bit hypotheses. [`Certificate.exclude`](Reduction.lean) translates an actual window to zero. [`verify_search.py`](../../checks/verify_search.py) cross-checks the implementation. |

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
make -C research check-spectral check-spectral-records check-abscissae THREADS=2
python3 checks/verify_search.py
python3 checks/verify_anchor.py
```

The [full C++ replay](../../research/verification/spectral.md#reproduce) also runs the large window. Its counters are evidence for the computer-assisted calculation. A proof of `Arithmetic` is still required for each table.
