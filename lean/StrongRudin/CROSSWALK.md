# Strong and super-strong Rudin · proof crosswalk

[Seven-page paper](../../preprint/strong-rudin/strong-rudin.pdf) · [TeX](../../preprint/strong-rudin/strong-rudin.tex) · [Lean inputs](README.md#remaining-inputs) · [Computation record](../../research/verification/spectral.md) · [Axiom audit](../tools/StrongAudit.lean)

The numbers below refer to the displayed equations of the paper. Names are in `StrongRudin` unless qualified otherwise. The [ordinary square-root bound](../RudinABC/CROSSWALK.md) has a separate proof.

| Status | Meaning |
|---|---|
| **Kernel** | Lean proves the indicated statement with the hypotheses in its type. |
| **Table** | The kernel checks an equality for one supplied bit table. The table's arithmetic validity is a separate proposition. |
| **External** | The paper invokes a mathematical result outside this Lean development. |
| **Open** | A formal input or a step needed to prove it is still missing. Executable tests are listed separately. |

The [joint theorem `strong_and_super_of_fixed_pivot`](Main.lean) takes [three inputs](README.md#remaining-inputs). `SmallCertificate` supplies a common small table, `Certificate 20 101` supplies the large window and `FixedPivot.Estimates` supplies three local inequalities. The original interfaces using `Through52`, `Unique52`, `EightRecords`, `Upper` and `ThreeLocalEstimates` are retained.

## §1 · The two conjectures

| Paper | Status | Lean statement and scope |
|---|---|---|
| Theorem 1, (S) and (SS) | **Kernel** | [`Claim`](Benchmark.lean) bounds the count by `bench N` for nonzero signed steps. [`SuperClaim`](Minimum.lean) characterizes equality at `Record N` for positive steps and squarefree gcd. The [current reduction](Main.lean) supplies `Determinant` internally. |
| Initial lengths through 52 | **Kernel** | [`eightRecords_iff`](EightRecords.lean) identifies `EightRecords` with `Through52 ∧ Unique52`. The eight lengths are 8, 13, 16, 23, 27, 36, 41 and 52. [González-Jiménez and Xarles, Theorem 1](https://arxiv.org/pdf/1301.5122) is cited as prior work. |
| First failing record | **Kernel** | [`RecordBlock.eightRecords_iff_exclusion`](RecordBlocks.lean) translates to the first hit, removes common dilations and rules out proper record blocks by induction. `RecordBlock.even` checks odd steps modulo 64. [`even_hit_index`](Parity.lean) and [`step24_unique`](Positions.lean) give the step restrictions. |
| Using the small table | **Kernel** | [`SmallCertificate.records`](PivotAverages.lean) proves `EightRecords` from `SmallCertificate` and `FixedPivot.Estimates`. The two remaining arithmetic obligations for this table are listed under §6. |
| (1) · benchmark positions | **Kernel** | [`root_identity`, `idx_strict`, `bench_lower`](Benchmark.lean) and [`index_iff`, `bench_le`, `record_iff`](Positions.lean). The paper counts hits from one, so $t_{j+1}$ is `idx j`. |
| (2) · common shortest counterexample | **Kernel** | [`from_short`, `make_short`, `primitive_of_record`](Minimum.lean) and [`span_bound`, `span_quadratic`](Benchmark.lean) give a primitive `Short` progression for $K\ge13$ with endpoint hits and $N-1\le t_K$. [`Short.even`, `Short.eight`](Parity.lean) and [`shifted_gap`, `Short.ne24`](Positions.lean) give $8\mid q$ and $q\ne24$. |
| (3) · $3\log q<32\max(K,249)$ | **Kernel** | [`FixedPivot.gap`](PivotAverages.lean) proves (3) from `FixedPivot.Estimates` for `Short`. `FixedPivot.record_cap` handles the shorter records directly. [`step_cap`](Gap.lean) gives the cutoff $2^{4000}$ in the finite range. |

## §§2–3 · From the spectral inequality to five hits

| Paper | Status | Lean statement and scope |
|---|---|---|
| §2, sources for (4) | **External** | OpenAI's [absolute spectral height inequality, Theorem 2.1, Lemma 2.4 and (3.11)](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf). The paper gives the first-order argument following [Lemma 4.1](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/paper.pdf). |
| (4) · rational marks and a heavy target | **Kernel** | [`rational_mark_balance`, `rational_mark_zero`, `heavy_flag`](FlagBalance.lean) are scalar implications under the specified mass, height and contact bounds. |
| (4) · actual spectral estimate | **Open** | Specialize the metric and the order-two mark on $[1,9/5)$, prove the geometric hypotheses and apply the isolated-layer estimate. [`spectral()`](../../research/tests/check_spectral.py) checks constants including 0.710 and 0.729. |
| (5) · pivot and fourth roots | **Kernel** | [`pivot_identity`, `plucker`, `fourth_identity`](Local.lean) give the product identity after dividing by the square roots of the index differences, the relation on the three minors and the formula for $\phi(t)-1$. |
| (6) · odd-prime contribution | **Kernel** | [`odd_surplus`, `odd_charge`, `contact_mass`](Local.lean) check the scalar gain, the branch charge and the contact inequality under a width bound. The old pivot average $17/40$ in `odd_charge` is unused in the fixed-pivot proof. |
| (6) · arithmetic at odd places | **Open** | Connect the actual minors to their widths and charges. For each odd prime write $u=v_p(b)$, $l=v_p(V)$, $r_p=\sum_{i=1}^4 v_p(D_i)$. Prove the mean width bound $3(u-r_p/2)/2$ and mean loss bound $3l/8+r_p/8$, then sum with $\log p$ weights. |
| §3, archimedean moment | **Kernel** | [`Archimedean.initialPhase_exact_expectation`, `initialPivotMoment_le`, `final_arch_mean_of_initial_squared`](Archimedean.lean) and [`FixedPivot.mean_le`, `value_le`](FixedPivot.lean) handle all 16 sign choices, all permutations of the four nonpivot hits and both fourth-root steps. The fixed-pivot moment bound is $4\sqrt3 L^2 b^4$. |
| §3, root choices and embeddings | **Kernel** | [`Archimedean.signedMean_eq_on`, `Archimedean.Lifts.meanOn_eq`](WeightedArchimedean.lean) and [`FixedPivot.weighted_mean_eq`](FixedPivot.lean) identify the fixed-pivot mean at every embedding and hence under natural weights of positive total. The field, roots satisfying the stated powers and embeddings are parameters. |
| (7) · Vandermonde and parity | **Kernel** | [`windowProductNat_eq`, `windowProductNat_pos`](ActualWindowUpper.lean) give the exact positive product. [`five_hit_product_dvd`, `five_hit_log_odd_complement_le`](DyadicVandermonde.lean) give $32\mid V$ and $O\le\log V-5\log 2$. This is separate from the local dyadic bound. |
| (7) · a single window | **Kernel** | [`FixedPivot.one_window`](FixedPivot.lean) combines the three open inequalities below with the archimedean bound, parity and $M\ge\log(q)/2$. The first hit may have index zero. |
| Jensen | **Kernel** | [`offset_log_positions_le`, `log_windowV`, `sum_windowLogV_upper`](VandermondeAverage.lean) and [`FixedPivot.sum_pivot_log`](PivotAverages.lean) bound the ten distances and the four pivot distances. The logarithmic savings are $\log(2^{15}/9)>8.19$ and $\log(32/3)>2.367$, respectively. |
| All $K-4$ windows | **Kernel** | [`FixedPivot.average`, `envelope`, `gap`](PivotAverages.lean) include the initial hit and use $U=3K^2/(2(K-4))$. The upper bound is $4.292\log U+2.388$. No endpoint correction is needed. |
| Records up to 52 | **Kernel** | [`FixedPivot.record_cap`](PivotAverages.lean) uses the first five hits, span at most 51 and $U=256$ to prove $q\le2^{3600}$ from the same `Estimates`. |

<a id="the-four-open-local-inequalities"></a>

### The three open local inequalities

[`FixedPivot.Estimates`](FixedPivot.lean) quantifies over $a,q>0$, $(a,q)=1$, $8\mid q$ and any five strictly increasing nonnegative positions at which $a+qn$ is square. For the largest root $b$, write $M=\log b$, $O=\log V_o$, $R=\sum_{i=1}^4\log D_i$ and $A=$ `FixedPivot.value q a n`. All terms use **one common pair** $B,G$.

| Term | Status | Inequality |
|---|---|---|
| `spec` | **Open** | $G+B+M+(O-R)/12\le2A-0.7$ |
| `odd` | **Open** | $0.021(M-R/2)-3O/8-R/8\le G$ |
| `dyadic` | **Open** | $-(17/4)\log 2\le B$ |
| `arch` | [**Kernel**](FixedPivot.lean) | $A\le(2M+\log L+0.976)/4+(3/2)\cdot1.19$ |

The common place construction and the three inequalities are separate steps.

| Paper step | Checked Lean statement | What remains |
|---|---|---|
| Common finite Galois field | [`CanonicalRadicalField.lifts`, `field_le_iff`](CanonicalRadicalField.lean) realize the radical choices in the least such field. | The local ramification arguments use the smaller field of a selected branch, not this common field. |
| Place weights and product formula | [`GlobalFinitePlaces.ofNumberField`, `product_formula_finite_window`](FixedPivotNumberFieldPlaces.lean) derive the normalized weights and product identity from actual number-field places. [`NumberFieldWindow.commonHeight_eq`](FixedPivotNumberFieldHeight.lean) identifies the common height with the actual global log-sup height. [`FixedPivotSpectral`](FixedPivotSpectral.lean) checks the coordinate-product averaging and the spectral conclusion under its pointwise hypotheses. | Identify the relative completion degrees and differential data used in the OpenAI bounds, discharge their pointwise applicability and account for payoffs outside the retained support. |
| Odd places | [`chartA_at_finitePrime`](FixedPivotFinitePrime.lean) evaluates the two sign cases at an actual place above an odd prime. [`oddUnitRadicalRamification`](OddUnitRadicalRamification.lean) proves the unramified unit-radical lemma for an invertible exponent. [`odd_at_common_places`](FixedPivotOddHandoff.lean) sums the odd bound using the same `G` as the spectral estimate. | Instantiate the local branch/charge tables and bound their actual payoffs. These theorems do not establish the odd inequality without those data. |
| Place above two | [`two_selected_ratio_roots_degree`, `ramification_le_sixteen_for_selected_ratio_roots`](DyadicSelectedTower.lean) bound the branch degree by 16 and give the ramification bound from normalized uniformizer data. | Establish the concrete normalization and derivative bounds and apply them to the same `B`. |

For the actual windows, [`actual_contact_of_hits`](FixedPivotNumberFieldContact.lean) proves the contact budget for all three marked coordinates. [`actual_rational_stop_of_hits`](FixedPivotRationalMark.lean) supplies the rational branch: either an active odd prime contributes at least twice its log on the full fiber, or the height is bounded below by the norm of a primitive integer pair.

For nonrational marks, [`actual_spec_from_isolated_pivots`](FixedPivotStableIngress.lean) specializes the stable spectral step to the actual minimal-polynomial degree, marks, height and normalized weights. [`actual_isolatedLayer_ingress`](SpectralIntegralActual.lean) checks the exact kernel integral. The per-frequency pivot bound (Lemma 2.4) and the stable bound (Theorem 2.1) remain explicit inputs. [`mass_eq_relative_ef`](FixedPivotCompletionWeights.lean) separates local tower multiplicity from absolute mass; the equality of the actual adic completion degree with relative (ef) remains separate.

For odd places, [`width_orders_of_pair_orders`](FixedPivotOddGaugedWidth.lean) connects the signed minors to the width table, and [`rowBound_from_beal_bounds`](FixedPivotOddActual.lean) derives its payoff bound from the sixteen actual paths and the stated first-coefficient bounds. The [odd chart](FixedPivotOddActual.lean) identifies the flag argument and treats a zero coefficient by capping at the width. [`oddRadicalRamificationAtPrime`](OddRadicalRamificationAtPrime.lean) needs the exponent and radicand to be units at the chosen prime, not globally. [`actual_odd_at_places`](FixedPivotOddActual.lean) constructs the common-place table and sums it without assuming a separate payoff, prime fiber, or transport. The remaining inputs are signed-minor data, the actual tame ratio tower and the first coefficient on the integral flag.

For the dyadic place, [`selected_tower_finite_place_ramification_le16`](DyadicFinitePlace.lean) derives the normalized uniformizer data from compatible finite places and proves the relative bound. It does not use the common field's degree or identify the specific dyadic base and its derivative.

[`actual_spectral_conjunct`](FixedPivotSpectralAtPlaces.lean) covers both mark degrees and averages over all legal radical choices using one common place list. Its inputs provide the two external spectral inequalities at each actual mark. The [p-adic comparison](FixedPivotPadicCompatibility.lean) checks the normalization of an inducing embedding and how a bound for the actual jet gives the chart premises. It does not construct the inducing embeddings or prove the Fontaine coefficient bound.

The [actual completion map](FixedPivotActualCompletion.lean) and [inducing embedding](FixedPivotInducingEmbedding.lean) now construct the normalized `F → ℂ_p` realization. The [shared coefficient](FixedPivotFontaineSharedJet.lean) identifies the odd and spectral clipped values, including the complementary charts on the ordinary branch. It uses the explicitly stated Beal Lemma 4.1 properties. The [relative completion degree](FixedPivotCompletionDegree.lean) is exactly the product of the ramification and residue degrees; the [absolute paper weight](FixedPivotSpectralMass.lean) agrees with the common list of places.

For the odd arithmetic, the [normalization](FixedPivotOddPlaceNormalization.lean) equates the two valuations at the same place, the [sign flip](FixedPivotOddPairFlip.lean) gives exact cancellation of the remainder pairs, and the [local unit root](OddLocalRadicalRamification.lean) has ramification index one even for a fractional radicand. The full signed-minor table and the nonunit ratio extensions are not yet derived.

At two the [actual base completion](DyadicBaseCompletion.lean) has ramification index four, the expected normalized value group and square roots of every element from the embedded `ℚ₂`. The [Eisenstein derivative](DyadicEisensteinDerivative.lean) checks the distinct-valuation bound. [`actual_dyadic_conjunct`](FixedPivotDyadicSum.lean) proves the dyadic sum from bounds on each actual derivative, using integrality of the homogeneous coordinates. Its input still needs the derivative step over the chosen base and tower.

[`shared_window_estimates`](FixedPivotSharedWindow.lean) collects the three inequalities with literally the same `B,G` and coefficient choices at the constructed embeddings. Its arguments display the still-open local arithmetic, dyadic and external spectral inputs instead of taking any of the three aggregate inequalities as a premise.

The common spectral input is derived by [`allMarkSpectralInputs_of_discriminant`](FixedPivotSpectralReady.lean) from the [uniform external statements](FixedPivotSpectralPaper.lean) of Theorem 2.1 and Lemma 2.4, using the same order-two pivot. [The constants](FixedPivotSpectralConstants.lean) supply the correction with Euler's constant and π. The finite list retains the discriminant primes, so omitted places [have ramification index one](FixedPivotDiscriminantSupport.lean). The [image of the same completion in `ℂₚ`](FixedPivotInducingEmbedding.lean) is finite over the actual `ℚₚ` and carries the exact normalized value group. This supplies a tame witness of index one for every nonzero global image at the omitted places. [The canonical spectral wrapper](FixedPivotSpectralCanonicalTame.lean) uses the same embedding for its coefficient choices and supplies the omitted-place witnesses without new field assumptions. [The Fontaine source adapter](FixedPivotFontaineSource.lean) constructs compatible roots in `ℂₚ` and derives existence and uniqueness for a fixed bracket from the exact algebraic lift equation in the first-order quotient. It supplies the shared coefficient choices and the per-mark spectral inputs, with no separate `Rspec` premise. [The tame specialization](FixedPivotFontaineTame.lean) supplies the index-one condition without a source hypothesis. [Integral Fontaine laws](FixedPivotFontaineIntegralLaws.lean) give the sign of the first coefficient of the prime and prove the two compatibility rules before taking the quotient, from the explicit integral-ring model laws; only Beal’s tame inequality is needed in that local adapter. [The actual Witt/Fontaine model](FixedPivotCpFontaine.lean) now uses Mathlib’s theta, the tilt of the [complete ring of integers of ℂₚ](FixedPivotCpAdic.lean), and literal Teichmüller brackets. Both theta kernels are generated by the chosen ξ; the proof uses [successive Witt division and an adic limit](AdicPrincipalKernel.lean). Lean checks regularity of ξ before the quotient, the integral bracket laws, and the square-zero surjection after the quotient. The algebraic lift at the base slot and the actual source slot reader still have to be supplied. The external spectral/tame estimates and the marked odd and dyadic calculations remain separate.

For the odd branch, [`signedMinorInput_of_physicalOrders`](FixedPivotOddMinorConstructor.lean) derives the table from the six actual pair orders. [`uniformizerRadical_ramification`](UniformizerRadicalRamification.lean) proves the index of the auxiliary uniformizer-root extension. The [signed Kummer rescaling](OddKummerSigned.lean) includes negative valuations. [Compatible primes in the compositum](OddCompositumPlaces.lean) lift the prescribed place and give the exact index from the two branch indices and the denominator divisibility. The actual radical compositum must still supply those branch indices. [The canonical signed minor table](FixedPivotCanonicalSignedMinor.lean) is computed from the physical orders; the flip budget follows from the actual product and the pivot valuation from the square hits. Its remaining local inputs are integrality at small order and the strict-chart signed order formula.

At two the [selected ratio tower](DyadicActualRatioTower.lean) uses the same final chart and the two actual roots over the chosen base. The [integral derivative adapter](DyadicIntegralDerivative.lean) transports the Beal bound across an integral power-basis expansion and checks the conversion to the actual window. On this exact tower, [restriction of the valuation](DyadicSelectedLocalField.lean) and [completion residue finiteness](DyadicCompletionResidue.lean) permit the [primitive residue lift](DyadicSelectedResidueLift.lean). [The intermediate generated by the lift](DyadicUnramifiedChosen.lean) has degree equal to the full residue degree, the same value group as the base, and integral elements polynomial in the lift with integral coefficients. [The uniformizer construction](DyadicUniformizerConstruction.lean) proves the block expansion and minimal-polynomial degree from residue surjectivity and calibrated uniformizers; [the basis](DyadicUniformizerBasis.lean) and [Eisenstein coefficients](DyadicUniformizerPolynomial.lean) are then checked. For the actual selected tower, [the integer residue map](DyadicUnramifiedResidueMap.lean) is onto and [the normalized valuation](DyadicNormalizeValueGroup.lean) recovers the relative scale from the genuine value groups. [The selected uniformizer theorem](DyadicSelectedUniformizer.lean) now gives the integral power basis and Eisenstein polynomial for this very tower. Its coefficients must still be matched to the same Beal derivative. [The integral power relation and chart norm adapter](DyadicSharedJetPowerRelation.lean) prove the remaining implication from Beal’s polynomial relation and the norm of the very same chart representative used on the spectral side, including the zero-coefficient case. They do not assume a derivation rule for unrelated representatives.

The [canonical extra support](FixedPivotCanonicalSupport.lean) retains both the odd arithmetic support and the actual field discriminant and gives a finite type of retained places. [Positive integral roots](FixedPivotPositiveRoots.lean) are derived from the square-hit assumptions; the corresponding local inequality has precisely the parameters of `FixedPivot.Estimates`.

The three inputs to `strong_and_super_of_fixed_pivot` are unchanged. [`branch_audit()`](../../research/tests/check_spectral.py) tests enumerated cases. The separate [five-pivot interface](WeightedArchimedean.lean) and its $K-5$ window argument remain available for compatibility.

## §§4–5 · Signs and the determinant

Write $Q=q/4$, $s=\omega(Q)$ and $Y=3K^2/8$. **Lean checks the entire determinant argument.** [`threeColumnBound_verified` and `determinant_verified`](ThreeColumn.lean) prove the corresponding propositions without further inputs. [`Short.large_step_lower`](Main.lean) gives $32K\le3\log q$ for every `Short` progression with $K\ge249$. The current route contradicts this bound through `FixedPivot.gap` from `FixedPivot.Estimates` in §3; `Upper` names the older rolling-pivot interface.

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
| Testing small multiples | **Kernel** | [`Anchor.recover`, `Anchor.fits`, `Anchor.necessary`, `Anchor.check_required`](Anchor.lean) prove recovery of the primitive ratio and, for $K\ge13$, necessity of the two-sided test up to $t_{248}=23002$. [`verify_anchor.py`](../../checks/verify_anchor.py) compares signed and dilated examples. |
| Arithmetic of a cleared bit | **Open** | Prove [`Arithmetic`](Reduction.lean) for each concrete table and [`RecordBlock.Arithmetic`](RecordBlocks.lean) for the small one. This includes the exact $5\le k\le12$ anchor test on record candidates. Instantiate the local symbol laws, descent, saturation, height data and `Abscissa.Law` on the curve. Certify the tested multiples and dilations and link their exclusions to the packed rows. The C++ tests are in [`quartet.hpp`](../../research/verification/quartet.hpp). |
| Exhaustion for arbitrary rows | **Kernel** | [`Search.check`, `Search.walk`](Checker.lean) implement the search. [`Search.choices_ok`](Search.lean) justifies bounding the next choice by placing the remaining hits from right to left. [`Search.bits_ok`, `Search.complete`, `Search.check_sound`](Search.lean) prove completeness and sound exclusion under the permitted-bit hypotheses. [`Certificate.exclude`](Reduction.lean) translates an actual window to zero. [`verify_search.py`](../../checks/verify_search.py) cross-checks the implementation. |

### What each search proves

In [`Certificate last stride`](Reduction.lean), `last` counts hits after the initial zero. The same rows must satisfy both `Search.check row stride last = true` and `Arithmetic last stride row`. The order of the two integer arguments changes between `Certificate` and `Search.check`.

| Range | Required input | Enumeration | Arithmetic |
|---|---|---|---|
| $5\le K\le8$ | `SmallCertificate` · span $t_K=7,12,15,22$ | **Table** · `Search.record_pass` checks four initial masks via `RecordBlock.pass`. | **Open** · `RecordBlock.Arithmetic table` |
| $9\le K\le12$ | Same table · $m_i\le12i$ | **Kernel** · [`RecordBlock.Candidate.nine_prefix`, `Candidate.exclude`](RecordBlocks.lean) reuse `Search.small_pass`. | **Open** · `RecordBlock.Arithmetic table` |
| $13\le K\le21$ | `Certificate 8 12` · 9 hits, $m_i\le12i$, span 96, $H_0=4600$ | **Table** · `Search.small_pass` proves `Search.check table 12 8 = true` for the exported rows. | **Open** · `Arithmetic 8 12 table` |
| $22\le K\le248$ | `Certificate 20 101` · 21 hits, $m_i\le101i$, span 2020, $H_0=4274$ | **Open** · `Search.check row 101 20 = true`. [`rank_window.cpp`](../../research/verification/rank_window.cpp) runs the search with 69 additional shapes tested before enumeration. | **Open** · `Arithmetic 20 101 row` |

[`replay_small.sh`](../../checks/replay_small.sh) runs the [exporter](../../checks/export_small.cpp) and [generator](../../checks/small.py) to create a temporary Lean file. `Search.splitFirst` checks the split by first positive offset. `pass1` through `pass12` use `decide +kernel`. `Search.joint_certificate` combines the record masks and the nine-hit result. Its two arguments are `Arithmetic 8 12 table` and `RecordBlock.Arithmetic table`. The original `Search.small_certificate` still accepts just the first. These generated declarations are checked separately from the library audit.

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
