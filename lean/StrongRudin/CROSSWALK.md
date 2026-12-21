# Strong and super-strong Rudin · proof crosswalk

[Seven-page paper](../../preprint/strong-rudin/strong-rudin.pdf) · [TeX](../../preprint/strong-rudin/strong-rudin.tex) · [Lean inputs](README.md#remaining-inputs) · [Computation record](../../research/verification/spectral.md) · [Axiom audit](../tools/StrongAudit.lean)

The numbers below refer to the displayed equations of the paper. Names are in `StrongRudin` unless qualified otherwise. The [ordinary square-root bound](../RudinABC/CROSSWALK.md) has a separate proof.

| Status | Meaning |
|---|---|
| **Kernel** | Lean proves the indicated statement with the hypotheses in its type. |
| **Table** | The kernel checks an equality for one supplied bit table. The table's arithmetic validity is a separate proposition. |
| **External** | The paper invokes a mathematical result outside this Lean development. |
| **Open** | A formal input or a step needed to prove it is still missing. Executable tests are listed separately. |

The [joint theorem `strong_and_super_of_actual_sources`](FixedPivotActualSources.lean) takes [four explicit inputs](README.md#remaining-inputs): two finite certificates, the spectral inequalities, and the tame first-coefficient bound. It discharges `FixedPivot.Estimates` on the actual windows. The earlier [entry point](Main.lean) taking `FixedPivot.Estimates` and the rolling-pivot interfaces are retained.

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
| (4) · actual spectral estimate | **Kernel from spectral sources** | [`actual_spectral_conjunct`](FixedPivotSpectralAtPlaces.lean) specializes the estimate to the actual marks. [`spectral()`](../../research/tests/check_spectral.py) checks constants including 0.710 and 0.729. |
| (5) · pivot and fourth roots | **Kernel** | [`pivot_identity`, `plucker`, `fourth_identity`](Local.lean) give the product identity after dividing by the square roots of the index differences, the relation on the three minors and the formula for $\phi(t)-1$. |
| (6) · odd-prime contribution | **Kernel** | [`odd_surplus`, `odd_charge`, `contact_mass`](Local.lean) check the scalar gain, the branch charge and the contact inequality under a width bound. The old pivot average $17/40$ in `odd_charge` is unused in the fixed-pivot proof. |
| (6) · arithmetic at odd places | **Kernel from tame derivative source** | [`actualGlobalBaseLaw`](FixedPivotOddActualGlobalBase.lean) and [`fourthStep_with_globalProvenance`](FixedPivotOddGlobalProvenance.lean) construct the actual local towers; [the joint window estimate](FixedPivotJointGlobalBase.lean) applies the source derivative bound and sums the certified leaf payoffs. |
| §3, archimedean moment | **Kernel** | [`Archimedean.initialPhase_exact_expectation`, `initialPivotMoment_le`, `final_arch_mean_of_initial_squared`](Archimedean.lean) and [`FixedPivot.mean_le`, `value_le`](FixedPivot.lean) handle all 16 sign choices, all permutations of the four nonpivot hits and both fourth-root steps. The fixed-pivot moment bound is $4\sqrt3 L^2 b^4$. |
| §3, root choices and embeddings | **Kernel** | [`Archimedean.signedMean_eq_on`, `Archimedean.Lifts.meanOn_eq`](WeightedArchimedean.lean) and [`FixedPivot.weighted_mean_eq`](FixedPivot.lean) identify the fixed-pivot mean at every embedding and hence under natural weights of positive total. The field, roots satisfying the stated powers and embeddings are parameters. |
| (7) · Vandermonde and parity | **Kernel** | [`windowProductNat_eq`, `windowProductNat_pos`](ActualWindowUpper.lean) give the exact positive product. [`five_hit_product_dvd`, `five_hit_log_odd_complement_le`](DyadicVandermonde.lean) give $32\mid V$ and $O\le\log V-5\log 2$. This is separate from the local dyadic bound. |
| (7) · a single window | **Kernel** | [`FixedPivot.one_window`](FixedPivot.lean) combines the three inequalities below with the archimedean bound, parity and $M\ge\log(q)/2$. The first hit may have index zero. |
| Jensen | **Kernel** | [`offset_log_positions_le`, `log_windowV`, `sum_windowLogV_upper`](VandermondeAverage.lean) and [`FixedPivot.sum_pivot_log`](PivotAverages.lean) bound the ten distances and the four pivot distances. The logarithmic savings are $\log(2^{15}/9)>8.19$ and $\log(32/3)>2.367$, respectively. |
| All $K-4$ windows | **Kernel** | [`FixedPivot.average`, `envelope`, `gap`](PivotAverages.lean) include the initial hit and use $U=3K^2/(2(K-4))$. The upper bound is $4.292\log U+2.388$. No endpoint correction is needed. |
| Records up to 52 | **Kernel** | [`FixedPivot.record_cap`](PivotAverages.lean) uses the first five hits, span at most 51 and $U=256$ to prove $q\le2^{3600}$ from the same `Estimates`. |

<a id="the-four-open-local-inequalities"></a>
<a id="the-three-open-local-inequalities"></a>

### The three local inequalities

[`FixedPivot.Estimates`](FixedPivot.lean) quantifies over $a,q>0$, $(a,q)=1$, $8\mid q$ and any five strictly increasing nonnegative positions at which $a+qn$ is square. For the largest root $b$, write $M=\log b$, $O=\log V_o$, $R=\sum_{i=1}^4\log D_i$ and $A=$ `FixedPivot.value q a n`. All terms use **one common pair** $B,G$.

| Term | Status | Inequality |
|---|---|---|
| `spec` | **Kernel from spectral sources** | $G+B+M+(O-R)/12\le2A-0.7$ |
| `odd` | **Kernel from tame derivative source** | $0.021(M-R/2)-3O/8-R/8\le G$ |
| `dyadic` | **Kernel on the common field** | $-(17/4)\log 2\le B$ via [`joint_dyadic_D2`](DyadicJointWindow.lean) |
| `arch` | [**Kernel**](FixedPivot.lean) | $A\le(2M+\log L+0.976)/4+(3/2)\cdot1.19$ |

The common place construction and the three inequalities are separate steps.

| Paper step | Checked Lean statement | What remains |
|---|---|---|
| Common finite Galois field | [`CanonicalRadicalField.lifts`, `field_le_iff`](CanonicalRadicalField.lean) realize the radical choices in the least such field. | The local ramification arguments use the smaller field of a selected branch, not this common field. |
| Place weights and product formula | [`GlobalFinitePlaces.ofNumberField`, `product_formula_finite_window`](FixedPivotNumberFieldPlaces.lean) derive the normalized weights and product identity from actual number-field places. [`NumberFieldWindow.commonHeight_eq`](FixedPivotNumberFieldHeight.lean) identifies the common height with the actual global log-sup height. [`FixedPivotSpectral`](FixedPivotSpectral.lean) checks the coordinate-product averaging and the spectral conclusion under its pointwise hypotheses. | Identify the relative completion degrees and differential data used in the OpenAI bounds, discharge their pointwise applicability and account for payoffs outside the retained support. |
| Odd places | [`chartA_at_finitePrime`](FixedPivotFinitePrime.lean) evaluates the two sign cases at an actual place above an odd prime. [`oddUnitRadicalRamification`](OddUnitRadicalRamification.lean) proves the unramified unit-radical lemma for an invertible exponent. [`odd_at_common_places`](FixedPivotOddHandoff.lean) sums the odd bound using the same `G` as the spectral estimate. | The actual tables and towers are constructed below; the named tame derivative statement remains external. |
| Place above two | [`two_selected_ratio_roots_degree`, `ramification_le_sixteen_for_selected_ratio_roots`](DyadicSelectedTower.lean) bound the branch degree by 16 and give the ramification bound from normalized uniformizer data. | The joint-field proof below supplies the normalization and derivative bounds. |

For the actual windows, [`actual_contact_of_hits`](FixedPivotNumberFieldContact.lean) proves the contact budget for all three marked coordinates. [`actual_rational_stop_of_hits`](FixedPivotRationalMark.lean) supplies the rational branch: either an active odd prime contributes at least twice its log on the full fiber, or the height is bounded below by the norm of a primitive integer pair.

For nonrational marks, [`actual_spec_from_isolated_pivots`](FixedPivotStableIngress.lean) specializes the stable spectral step to the actual minimal-polynomial degree, marks, height and normalized weights. [`actual_isolatedLayer_ingress`](SpectralIntegralActual.lean) checks the exact kernel integral. The per-frequency pivot bound (Lemma 2.4) and the stable bound (Theorem 2.1) remain explicit inputs. [`mass_eq_relative_ef`](FixedPivotCompletionWeights.lean) separates local tower multiplicity from absolute mass; the equality of the actual adic completion degree with relative (ef) remains separate.

For odd places, [`width_orders_of_pair_orders`](FixedPivotOddGaugedWidth.lean) connects the signed minors to the width table, and [`rowBound_from_beal_bounds`](FixedPivotOddActual.lean) derives its payoff bound from the sixteen actual paths and the stated first-coefficient bounds. The [odd chart](FixedPivotOddActual.lean) identifies the flag argument and treats a zero coefficient by capping at the width. [`oddRadicalRamificationAtPrime`](OddRadicalRamificationAtPrime.lean) needs the exponent and radicand to be units at the chosen prime, not globally. [`actual_odd_at_places`](FixedPivotOddActual.lean) constructs the common-place table and sums it without assuming a separate payoff, prime fiber, or transport. The remaining inputs are signed-minor data, the actual tame ratio tower and the first coefficient on the integral flag.

For the dyadic place, [`selected_tower_finite_place_ramification_le16`](DyadicFinitePlace.lean) derives the normalized uniformizer data from compatible finite places and proves the relative bound. It does not use the common field's degree or identify the specific dyadic base and its derivative.

[`actual_spectral_conjunct`](FixedPivotSpectralAtPlaces.lean) covers both mark degrees and averages over all legal radical choices using one common place list. Its inputs provide the two external spectral inequalities at each actual mark. The [p-adic comparison](FixedPivotPadicCompatibility.lean) checks the normalization of an inducing embedding and how a bound for the actual jet gives the chart premises. It does not construct the inducing embeddings or prove the Fontaine coefficient bound.

The [actual completion map](FixedPivotActualCompletion.lean) and [inducing embedding](FixedPivotInducingEmbedding.lean) now construct the normalized `F → ℂ_p` realization. The [shared coefficient](FixedPivotFontaineSharedJet.lean) identifies the odd and spectral clipped values, including the complementary charts on the ordinary branch. It uses the explicitly stated Beal Lemma 4.1 properties. The [relative completion degree](FixedPivotCompletionDegree.lean) is exactly the product of the ramification and residue degrees; the [absolute paper weight](FixedPivotSpectralMass.lean) agrees with the common list of places.

For the odd arithmetic, the [normalization](FixedPivotOddPlaceNormalization.lean) equates the two valuations at the same place, the [sign flip](FixedPivotOddPairFlip.lean) gives exact cancellation of the remainder pairs, and the [local unit root](OddLocalRadicalRamification.lean) has ramification index one even for a fractional radicand. The actual signed-minor table and nonunit ratio extensions feed the joint calculation.

At two, [`actual_dyadic_base_integral_powers`](DyadicBaseIntegralPowers.lean) constructs the eight-generator expansion of every base integer from the actual four residue digits and completeness. [`actual_dyadic_base_first_bound`](DyadicBaseFirstCoefficients.lean) bounds the first coefficient on this actual base by 4 using the exact norm on the bottom field and the scalar coefficient bound. [The scalar transport](DyadicScalarEmbedding.lean) identifies the canonical copy of the dyadic rationals in the chosen embedding, and [the scalar jet](DyadicScalarLocalJet.lean) proves the integral coefficient bound for its actual dyadic integers. [`canonical_chosen_dyadic_integral_derivative_data`](DyadicChosenIntegralDerivativeData.lean) restricts the single canonical jet along the [actual scalar tower](DyadicSelectedScalarJet.lean), proves the norm-four bound in the unramified intermediate, and uses that same ring as the coefficient ring of the ramified expansion. [The integral polynomial estimate](DyadicIntegralRootDerivative.lean) lifts the actual defining polynomial and propagates a generator bound to the whole power expansion. [The actual ramified derivative bound](DyadicRamifiedMinpolyBound.lean) rules out cancellation by distinct fractional valuations and gives exponent $271/64$. [The bound for all integral elements](DyadicSelectedIntegralFirstBound.lean) includes the same canonical first coefficient of [either orientation of the second ratio](DyadicOrientedRatioFirst.lean). [The actual affine chart](DyadicAffineNormalization.lean) selects an integral orientation, identifies the maximal denominator and proves the projective size bound. [The norm gain](DyadicAffineNormCost.lean) and [logarithmic cancellation](FixedPivotDyadicAffineLog.lean) are formalized once the precise affine integral defect is supplied. [The literal affine identity](DyadicAllAffineDefects.lean) checks all three charts using the same Fontaine lift. [The common finite Galois field](CanonicalJointDyadicField.lean) contains both the original radicals and the dyadic base before any place is chosen. [The dyadic contraction](DyadicGlobalOrientedFirst.lean) supplies the actual calibrated base at every selected place. [`joint_dyadic_D2`](DyadicJointWindow.lean) proves the exact dyadic input at every retained place without an external derivative theorem.

At two the [actual base completion](DyadicBaseCompletion.lean) has ramification index four, the expected normalized value group and square roots of every element from the embedded `ℚ₂`. The [Eisenstein derivative](DyadicEisensteinDerivative.lean) checks the distinct-valuation bound. [`actual_dyadic_conjunct`](FixedPivotDyadicSum.lean) proves the dyadic sum from bounds on each actual derivative, using integrality of the homogeneous coordinates. Its input still needs the derivative step over the chosen base and tower.

[`shared_window_estimates`](FixedPivotSharedWindow.lean) collects the three inequalities with literally the same `B,G` and coefficient choices at the constructed embeddings. Its arguments display the still-open local arithmetic, dyadic and external spectral inputs instead of taking any of the three aggregate inequalities as a premise.

The common spectral input is derived by [`allMarkSpectralInputs_of_discriminant`](FixedPivotSpectralReady.lean) from the [uniform external statements](FixedPivotSpectralPaper.lean) of Theorem 2.1 and Lemma 2.4, using the same order-two pivot. [The constants](FixedPivotSpectralConstants.lean) supply the correction with Euler's constant and π. The finite list retains the discriminant primes, so omitted places [have ramification index one](FixedPivotDiscriminantSupport.lean). The [image of the same completion in `ℂₚ`](FixedPivotInducingEmbedding.lean) is finite over the actual `ℚₚ` and carries the exact normalized value group. This supplies a tame witness of index one for every nonzero global image at the omitted places. [The canonical spectral wrapper](FixedPivotSpectralCanonicalTame.lean) uses the same embedding for its coefficient choices and supplies the omitted-place witnesses without new field assumptions. [The Fontaine source adapter](FixedPivotFontaineSource.lean) constructs compatible roots in `ℂₚ` and derives existence and uniqueness for a fixed bracket from the exact algebraic lift equation in the first-order quotient. It supplies the shared coefficient choices and the per-mark spectral inputs, with no separate `Rspec` premise. [The tame specialization](FixedPivotFontaineTame.lean) supplies the index-one condition without a source hypothesis. [Integral Fontaine laws](FixedPivotFontaineIntegralLaws.lean) give the sign of the first coefficient of the prime and prove the two compatibility rules before taking the quotient, from the explicit integral-ring model laws; only Beal’s tame inequality is needed in that local adapter. [The actual Witt/Fontaine model](FixedPivotCpFontaine.lean) now uses Mathlib’s theta, the tilt of the [complete ring of integers of ℂₚ](FixedPivotCpAdic.lean), and literal Teichmüller brackets. Both theta kernels are generated by the chosen ξ; the proof uses [successive Witt division and an adic limit](AdicPrincipalKernel.lean). Lean checks regularity of ξ before the quotient, the integral bracket laws, and the square-zero surjection after the quotient. [The base slot](FixedPivotActualBaseSlot.lean) is now constructed on these actual rings. [The square-zero lifting proof](SquareZeroNumberFieldLift.lean) uses one exact correction at a separable primitive element and proves uniqueness, so this is the restriction of any source lift with the same reduction. [The p-adic scalar lift](FixedPivotPadicScalarLift.lean) uses the Witt-vector copy of ℤₚ and localization, thus supplying the same quotient to finite local extensions as well. [The literal spectral reader](FixedPivotActualSlotRead.lean) uses the two ordered readings of the actual shifted integral lattice in the first-order quotient. It extends the rational shifts to real shifts without defining the reader by the desired integral formula. The pivot minimum, the rational-shift sum, the stable-height inequality, and the tame derivative estimate remain explicit source statements. [Compatible local jets](FixedPivotLocalJet.lean) restrict to the same global lift and its exact first-coefficient relation. Their [sum, product and power rules](LocalJetDefects.lean) have integral defects proved directly from the actual θ kernel.

[`radical_spectral_only`](FixedPivotPublishedSpectral.lean) proves the spectral inequality for the constructed canonical radical field and its actual place window. The exact published spectral assertions and Beal's tame estimate are explicit inputs; no local odd or dyadic lower bound is used here.

For the odd branch, [`signedMinorInput_of_physicalOrders`](FixedPivotOddMinorConstructor.lean) derives the table from the six actual pair orders. [`uniformizerRadical_ramification`](UniformizerRadicalRamification.lean) proves the index of the auxiliary uniformizer-root extension. The [signed Kummer rescaling](OddKummerSigned.lean) includes negative valuations. [Compatible primes in the compositum](OddCompositumPlaces.lean) lift the prescribed place and give the exact index from the two branch indices and the denominator divisibility. [The finite radical compositum](OddFiniteCompositum.lean) uses the prescribed generator and an actual root of the uniformizer; the signed valuation factor leaves an actual unit. [`oddActualKummerIndex`](OddActualKummerIndex.lean) applies both chosen-prime index theorems to that compositum, and [`oddActualKummerIndex_gcd`](OddActualKummerGcd.lean) gives the actual number-field index directly from the signed order. [The canonical signed minor table](FixedPivotCanonicalSignedMinor.lean) is computed from the physical orders; the flip budget follows from the actual product and the pivot valuation from the square hits. [Low-order pair arithmetic](FixedPivotLowNatArithmetic.lean) derives nonnegative integral orders for the actual signed pairs from the square hits. [`actualWindow_hNat`](FixedPivotActualWindowLowNat.lean) discharges the low-budget integrality condition for every physical pair in the same place window. [`oddNumberFieldKummerDenom`](OddNumberFieldKummerDenom.lean) obtains the denominator divisibility directly at the chosen prime from the fourth-root equation; [`oddNumberFieldCompositumIndex`](OddNumberFieldCompositumIndex.lean) proves the auxiliary uniformizer index and assembles the tower on the rings of integers. [The genuine signed-minor constructor](FixedPivotGenuineSignedMinor.lean) proves the strict Chart A formula and builds the table from the actual normalized valuation and the physical roots, without assumed entry orders. [`signedMinorInputAt`](FixedPivotSelectedPlaceMinor.lean) constructs this table at the actual finite place, without parameters for order normalization or nonvanishing. [`oddNumberFieldLocalRadical`](OddNumberFieldLocalRadical.lean) proves the unit-radical index in the same number-field rings of integers; the rescaled root is identified at the chosen pair of primes in the exact number-field Kummer calculation. [`radical_odd_of_local_source`](FixedPivotOddLocalJetAssembly.lean) derives the second aggregate inequality once the leafwise tame witnesses and Beal's exact local derivative estimate are supplied. The local coefficient is transported by equality of the image of the argument, without assuming an embedding of the whole global field into the smaller local field. [The two-step leaf calculation](FixedPivotOddLeafRamification.lean) proves the actual branch profile and realizes each tame witness from the quadratic base and the exact local fourth-root law. [`joint_windowEstimates_of_odd_towers`](FixedPivotJointWindowEstimates.lean) assembles all three inequalities with the same weights and coefficients; it keeps the odd base, the compatible local-field realization of the fourth-root law, and the explicit spectral and Beal source theorems as inputs.

At two the [selected ratio tower](DyadicActualRatioTower.lean) uses the same final chart and the two actual roots over the chosen base. The [integral derivative adapter](DyadicIntegralDerivative.lean) transports the Beal bound across an integral power-basis expansion and checks the conversion to the actual window. On this exact tower, [restriction of the valuation](DyadicSelectedLocalField.lean) and [completion residue finiteness](DyadicCompletionResidue.lean) permit the [primitive residue lift](DyadicSelectedResidueLift.lean). [The intermediate generated by the lift](DyadicUnramifiedChosen.lean) has degree equal to the full residue degree, the same value group as the base, and integral elements polynomial in the lift with integral coefficients. [The uniformizer construction](DyadicUniformizerConstruction.lean) proves the block expansion and minimal-polynomial degree from residue surjectivity and calibrated uniformizers; [the basis](DyadicUniformizerBasis.lean) and [Eisenstein coefficients](DyadicUniformizerPolynomial.lean) are then checked. For the actual selected tower, [the integer residue map](DyadicUnramifiedResidueMap.lean) is onto and [the normalized valuation](DyadicNormalizeValueGroup.lean) recovers the relative scale from the genuine value groups. [The selected uniformizer theorem](DyadicSelectedUniformizer.lean) now gives the integral power basis and Eisenstein polynomial for this very tower. [The exponent normalization](DyadicUniformizerExponents.lean) shows the uniformizer degree is at most 16 and that its raw exponent gives the normalized order `1/(4e)`. The leading derivative exponent is at most `271/64 < 17/4`. [Both integral expansions](DyadicSelectedIntegralPowers.lean) now have the required degree bounds on this exact tower. The [restriction into ℂₚ](DyadicCpEmbedding.lean) uses the canonical completion map on precisely the same final chart and verifies the coefficients’ raw valuation scale and the uniformizer’s logarithmic norm. The derivative bound for this common jet still requires the remaining arithmetic assembly. [The integral power relation and chart norm adapter](DyadicSharedJetPowerRelation.lean) prove the remaining implication from Beal’s polynomial relation and the norm of the very same chart representative used on the spectral side, including the zero-coefficient case. They do not assume a derivation rule for unrelated representatives.

The [canonical extra support](FixedPivotCanonicalSupport.lean) retains both the odd arithmetic support and the actual field discriminant and gives a finite type of retained places. [Positive integral roots](FixedPivotPositiveRoots.lean) are derived from the square-hit assumptions; the corresponding local inequality has precisely the parameters of `FixedPivot.Estimates`.

For the odd base, [`restrictedPlace_raw_nat_factorization`](FixedPivotOddRestrictedRaw.lean) gives the exact raw order of each distance at the contracted prime. [`actualFourSquareAdjunction`](FixedPivotOddActualFourSquares.lean) adjoins the four physical roots and proves the absolute index, including the exact low-order case. [`actualGlobalBaseLaw`](FixedPivotOddActualGlobalBase.lean) transports this to every reordered initial ratio. [The fourth-root step](FixedPivotOddGlobalProvenance.lean) preserves the same chosen place and supplies the actual indexed completion at each extension.

[`actual_fixedPivot_estimates`](FixedPivotActualSources.lean) proves the three estimates together for each genuine five-hit window. It needs only the two named source statements, with no extra base, tower, or local inequality argument. [`branch_audit()`](../../research/tests/check_spectral.py) tests enumerated cases. The separate [five-pivot interface](WeightedArchimedean.lean) and its $K-5$ window argument remain available for compatibility.

The independent proof of the source inequalities remains open. For Theorem 2.1, the [centered symmetric trace](Source21Trace.lean) and [integer clipping bound](Source21Clipping.lean) verify the exact trace and finite exchange-cost steps; they do not prove packet realization, global volume comparison, or the real limiting argument. For Lemma 2.4, [integral column changes](Pivot24KernelCore.lean) identify the second-layer output given the two-column kernel description, and [quotient reduction](Pivot24QuotientReductionCore.lean) justifies the precise cancellation after reduction (not cancellation of the nilpotent element itself). Their identification with actual Fontaine lifts and the attained minima is still open in the compiled library. For the local tame statement, the [tame Eisenstein term comparison](TameEisensteinOrder.lean) proves exact derivative order in an additive filtration under the indicated term orders. The [compatible bracket change](TameCompatibleBracketCore.lean) preserves the principal factor of the evaluated error. The actual derivation, residue and power basis construction, and field-specific comparison are still separate.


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

[Three-root alignment](TripleRootBound.lean) checks the integral Vandermonde gap and its numerical thresholds once divisibility, a bound on the squared span, and the indicated large prime-column products have been supplied. The proof that those inputs hold for short counterexamples, particularly the low-column cases, is separate.

The [integer short-counterexample model](ThirdShortModel.lean) checks the opposite step bound for the three windows after specifying the actual hit indices, their prior bounds, a decreasing pairwise-coprime column list with product $q/4$, and a half-gap divisibility for equal signs. It uses [tail span certificates](ThirdTailSpan.lean), [three aligned indices](ThreeAgree.lean), [the signed product of the gaps](ThreeSignDivisors.lean), [the bounded column cases](SmallStepColumns.lean), and [the exact residue-period proof for steps up to 156](SmallStepExclusion.lean). For $9\le K\le248$, its third-multiple exclusion combines that lower bound with the homogeneous slope formula. Providing these inputs from the existing `Short` and actual normalized shape in `Certificate.exclude` is still a separate wiring step; the arithmetic obligation of the unchanged production tables is not discharged. The [early-record certificate](ThirdEarlyRecords.lean) proves `exact_early_records` and `early_third` for $(K,M)=(5,7),(6,12),(7,15),(8,22)$: it certifies the square positions for the positive primitive third-multiple step, divisible by 8 and not 24, under the stated slope relation and square anchor. Connecting the geometric and actual progression inputs is still separate. The [integer ingress](ThirdShortIntIngress.lean) constructs the model from `Fin K` integer roots and indices with signed block congruences: `IntSource.toData` derives the half-gap divisibility and sorts the blocks, preserving their product, pairwise coprimality, and count. [`ActualRootBlocks`](ActualRootBlocks.lean) derives the signed prime-power congruences (including the prime two) from the original square equations, primitivity and the prime-factor list, and proves the half-gap condition on those same roots. [`ActualIntSourceTransport`](ActualIntSourceTransport.lean) checks that sorting the blocks preserves their exact product $q/4$, the original roots and signs, and the half-gap relation indexed by block value. [The third-multiple guard](ThirdCertificateGuard.lean) preserves the same four physical roots under normalization and reflection. With the already stated short-window data it eliminates the actual same-root third multiple from the disjunction “allowed row or third multiple”; it does not establish the disjunction for the production rows. The [third-only row constructor](ThirdOnlyRows.lean) is conservative: a cut is used only with an explicit certificate that the only remaining odd multiple is 3 and the same-root signed recovery holds. [The multiplier-cap audit](ThirdMaskAudit.lean) shows that both numerical caps retain at least 3, 5, 7 and 9 before the modular tests (or return the sentinel). Existing mixed-multiplier rows do not become certified by either result. Constructing `IntSource` from the actual Mathlib-dependent `Short` and `RootData` remains open.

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

For the normalized quartet $(0,1,2,11)$, [the integer duplication certificate](Pilot01211DuplicateContent.lean) gives a homogeneous Bézout bound for a primitive pair. [Reducing modulo 32](Pilot01211DyadicContent.lean) sharpens the bound to $3{,}920{,}400$, attained among primitive coordinate pairs. [For positive coordinates](Pilot01211PositiveHeight.lean), the reduced doubled height $H'$ satisfies $H^4\le 15{,}681{,}600\,H'$ and $H'\le32{,}400\,H^4$; the actual group-law link is separate. [The reduced chord estimate for $(0,1,2,4)$](Pilot0124ChordBits.lean) bounds the paired binary-log height error by nine. [The signed recurrence coordinates](Pilot01211RecurrenceCoordinates.lean) check the two rational chord charts at $(2,22)$ and $(2,-22)$ and their duplication polynomial identities. [A direct dyadic check](Pilot01211DyadicAperiodic.lean) verifies nonrepetition for positive iterates of the rational tangent chart, with the denominator order growing by two per doubling from the stated seed. Connecting that chart and seed to actual group multiplication, and the canonical height and saturation certificates, remains separate.

### What each search proves

In [`Certificate last stride`](Reduction.lean), `last` counts hits after the initial zero. The same rows must satisfy both `Search.check row stride last = true` and `Arithmetic last stride row`. The order of the two integer arguments changes between `Certificate` and `Search.check`.

**Finite certificate ingredients.** [`Search.check_eq_true_iff_firstOffset_live`](FirstOffsetSearch.lean) proves exactly which first offsets must be checked: up to 12 for the small search and 101 for the 21-hit search. These lemmas do not assert that the production branches pass or that the supplied rows are sound. [The fixed-pair coloring lemma](BoundedTraversalPilot.lean) proves that fewer colors than required hits suffices to rule out a continuation, tested on a bounded synthetic branch. A separate bounded test shows that the depth, last hit, and tail bitmap do not determine a branch outcome.

A [compact replay](CompactCoverage.lean) recomputes the original prefixes and masks, and either checks every live child or closes a node by a verified cap or fixed-pair coloring. A successful replay proves the original `Search.check` Boolean without running the reference walk. On a [historical 13-hit fixture](CompactRecordFixture.lean), a nine-color certificate verifies the node at offsets `[0,2,17]` using only the consulted exported rows. This checks a single real frontier node relative to those rows; it is not a certificate for the complete historical branch or the current 21-hit search.

The [opt-in archived replay](../../research/verification/Record13CompactBranch.md) checks the entire historical 13-hit branch beginning at `[0,2]`: Lean checks 45 children separately and composes the original verifier's result. This uses the frozen historical table, not its arithmetic correctness. [Refinement and splicing](RefinementReplay.lean) justify composing checked children and reusing checks from larger masks or less restrictive tables.

The [current-table compact replay](../../research/verification/ProductionNineSixCompact.md) checks all 18 children of the nine-hit stride-12 branch `[0,6]` on the actual small export. [Sparse row comparisons](SparseRowReplay.lean) transfer a valid conservative check to the production rows by inspecting only the declared cuts in the live window. All unlisted cuts remain allowed.

[Independent first-offset shards](ShardedReplay.lean) compute their exact starting masks and compare only declared cuts against one common production table. The roster rejects missing, duplicate or out-of-range offsets. The result for stride 101 composes 101 individually checked shards without replaying the whole search. The small two-shard test uses different cut lists; it is not a production witness.

[Ranked union coloring](RankedUnionPrune.lean) checks only the first mandatory future offsets and allows a different old pair to witness each incompatibility. The [opt-in adaptive 21-hit replay](../../research/verification/adaptive_twentyone/README.md) verifies one actual terminal subnode of the large search using finite comparisons to recorded row bits. It is not a first-offset branch certificate. The [neighboring high-band replay](../../research/verification/adaptive_twentyone_neighbors/README.md) adds child 491 and composes with child 498: `AdaptiveTwentyoneNeighbors.high_children_of_verified` closes next choices 466–505 under the same actual parent, relative to the explicitly compared production bits. It does not certify the stored arithmetic. The [lower-band and parent replay](../../research/verification/adaptive_twentyone_lower/README.md) covers all 61 lower choices with nine packed cuts; `AdaptiveTwentyoneLower.parent_of_verified` then proves complete coverage of the fixed parent, subject to the three explicit comparisons and its path bits. This is one full five-hit subtree, not a complete first-offset branch. An independent [adjacent sibling band](../../research/verification/adaptive_twentyone_band390/README.md) checks choices 390–403 below $[0,101,102,303]$: `AdaptiveTwentyoneBand390.children_390_403` transfers the four checked projected walks to every actual choice in that band, subject to the finite production comparison and its arrival bit. Lower labels and arithmetic soundness remain open for that band replay. The independent [forward-neighbor certificate](../../research/verification/adaptive_twentyone_fan/README.md) rules out nine hits over the entire prefix $[0,101,102,303]$, relative to a sparse relaxation. `ForwardDegree.no_nine_of_raw` isolates the row comparison. The same opt-in replay checks all 409 required rows against the archived C++ transcript; it does not establish the arithmetic correctness of that transcript or equality with a full production table. The independent sibling certificate `Sibling302.no_nine_of_verified` covers the prefix ending in 302 under its own 662-row comparison, rather than reusing the conclusion for 303. `Sibling302.archived302_checked` proves that comparison on the recorded C++ rows, not the arithmetic that produced them. The distinct sibling ending in 300 has an [eight-position replay](../../research/verification/adaptive_twentyone_fan/README.md) with its own finite 644-row premise. The [collective pair-support replay](../../research/verification/collective_arc_303/README.md) checks the prefix ending in 303 with a common sequence of nine deletions and fewer normalized cut shapes than the earlier certificate. These scoped certificates do not close the full first-offset branch.

[A smaller-window implication](../../research/verification/sorted_signs/RationalRecordWindow.lean) uses the first maximizer of a scaled hit index. Under its stated suffix lower bounds it caps the small span at 82 and, for $K\le209$, the large span at 1706. It does not replace the existing production windows or discharge any traversal. [The mixed terminal replay](../../research/verification/core_reconstruction/Core840Terminal.lean) checks only last offsets 1796–1798 under one actual 20-hit prefix. The middle uses the exact short-record obstruction; the two neighbors have separate recorded row premises. [A separate row-free cut](../../research/verification/core_reconstruction/Core840Parent.lean) rules out every extension of the genuine stride-101 prefix containing the full core, in the primitive short-record context. The older slope-90 prefix has only one child containing that literal core. [The affine tag](../../research/verification/core_reconstruction/Core840AffineTag.lean) checks any forward translation of the core and gives the corresponding short-record exclusion. [The reflected core](../../research/verification/core_reconstruction/Core840Reflection.lean) is impossible even without a record-span assumption under the stated step cap; the strict stride-101 geometry independently rules out reflection.

[A separate earlier-position certificate](../../research/verification/early_1578/README.md) uses 14 indices already present at the old repair ending in 1578. It rules that subconfiguration out under the positive step cap alone by forcing 369 distinct certified primes to divide the step. The result does not use the old full 20-hit core, primitive gcd, or any quartet row. Its executable tag at the named 19-hit parent accepts only the final choice 1578, not every continuation.

[The bounded row constructor](ShapeLift.lean) transports safety from normalized keys to raw offsets in either orientation and at every admissible dilation. Its premise is a proof excluding both orientations inside the bound, not a claim that the exported exclusions already meet it. [The finite orientation checker](BoundedShapeCheck.lean) enumerates precisely $1\le g\le\lfloor M/D\rfloor$, $0\le x\le M-gD$ and both orientations for positive normalized diameter $D$. Its proof uses a separate soundness statement for the Boolean arithmetic check on raw candidates.

[Fermat’s four-square descent](Fermat0123Descent.lean) excludes the normalized key $(0,1,2,3)$ with no elliptic-curve, imported theorem, or finite-enumeration input. The proof works for every nonzero progression step, translation, and positive dilation; reversal handles the other orientation. The resulting conservative row constructor clears just this key. It is not a proof of the existing exported rows, which are unchanged.

[The record-anchor checker](RecordAnchorExact.lean) counts actual squares over each candidate record span and does not use the 13-hit threshold of `Anchor.check`. [The progression-to-curve construction](QuartetProgression.lean) produces the genuine rational point and signed slope, including reflected or dilated quartets. [The chord and tangent identities](QuartetProgressionHalving.lean) give an explicit affine half for the translate by the distinguished point. Identification with a global group proof, saturation and height coverage still need to be supplied.

For the single quartet $(0,1,2,11)$ at dilation one, [modular witnesses](QuartetPilotMultipliers.lean) verify the exclusions for odd multipliers from 7 to 21 under the curve law and proposed slope. The third multiple yields step 120 and anchor value 49; [the separate record test](QuartetPilotRecord.lean) rules it out in all eight short-record windows, using the same curve and slope premises. The progression has many squares over a longer interval, so the two exclusions must not be conflated. [The odd local-pair lemma](OddLocalPairsFirst.lean) handles the integral-argument case divisible by an odd prime, not the full rational symbol.

For the same single quartet, the [core arithmetic pilot](Pilot01211Core.lean) checks the exact height of the reduced 32nd-multiple abscissa, a conditional multiplier cap, and all 24 modular data rows from 23 through 69. The [finite descent pilot](Pilot01211Finite.lean) checks eight surviving classes and two reduction counts. The [span bound](RecordPilotRank.lean) proves that every increasing list of at least thirteen hits of $49+120n$ violates the quadratic span requirement. These verified core computations still need the group, valuation, height and sieve interfaces of the general arithmetic certificate; they do not authorize clearing this normalized key. [The modular bridge](PilotModBridge.lean) transfers the checked natural recurrence to the exact unreduced integer congruence, denominator coprimality and reference square mask. [The outside-differences lemma](OutsideDifferencesSupport.lean) formalizes the pairwise prime-divisibility and parity steps for nonzero factors, assuming the required primitive valuation data.



For $(0,1,2,11)$, the [literal modular-sieve proof](Pilot01211CoreSieve.lean) cancels the unit denominator directly in the integers and transfers the 24 checked rows to actual square witnesses in either physical orientation. For odd multipliers from 23 through 69 it rules out nine distinct hits in 97 terms, given the unreduced integer slope equation and primitive Bézout identity. No `ZMod` or `Finset` transfer is used for the list count. [The dilated third-multiple test](Pilot01211Dilated.lean) derives the only two primitive possibilities, $(g,q)=(1,120)$ and $(3,40)$, from its exact slope in the short records and proves a list-count bound in all eight windows. It does not assert this slope for an arbitrary actual curve point. [The step-forty span bound](Pilot01211LongGap.lean) extends the third-multiple classification to all allowed dilations in 97 terms when the anchor is a square and `q ≠ 24`. The $q=40$ progression really has a valid nine-hit chain with this quartet, but every list of at least thirteen of its hits violates the short quadratic span bound. [The signed factorization adapter](Pilot01211MaskSupport.lean) supplies membership in the exact finite mask list once outside factors are represented by a square; obtaining that factorization and instantiating the global curve and height data remain open.

[Propagation of integrality](QuartetInfinityKernel.lean) proves that if a finite multiple has integral abscissa, then the initial finite coordinate is integral, assuming the stated addition polynomial on the trace. [The saturation arithmetic](Pilot01211SaturationIngress.lean) uses two positive square ratios and two integral translated abscissae to obtain the exact divisor bounds and force the reduced slope to be zero. [Two line evaluations and a tangent double](Pilot01211SecantSaturation.lean) supply those square ratios without invoking a general Kummer homomorphism. Identifying the addition and translation relations on actual rational points and the separate torsion argument remains necessary.

[The scaled sieve](Pilot01211ScaledConclusion.lean) covers all 264 combinations of odd multiplier 5 through 69 and dilation 1 through 8 for the single quartet $(0,1,2,11)$: under its exact integer slope equation, either orientation leaves at most eight hits in 97 terms. [The separate fifth-multiple check](Pilot01211Effective.lean) gives primitive slope recovery for every dilation and tests a realized example. [The height constants](Pilot01211HeightCap.lean) give the numerical caps 69 and 67 at the two table heights if the exact height-law premises hold. [The literal equation at three](Pilot01211LocalThree.lean) rules out order one in the first two factors. [The 3-adic order argument](Pilot01211ThreeParity.lean) proves that all three nonzero factors in the literal $(0,1,2,11)$ model have even order at 3 and strips their square 3-part. It also checks the three zero-factor masks. The [checks at 5 and 11](Pilot01211LocalFiveEleven.lean) identify coincident pairs and the exact order-one residue condition at 5 for this same shape. The [order-one branch at 11](Pilot01211ElevenUnit.lean) further restricts the divided factor to five residue classes. The general shape table is not covered. [Successive tangents](Pilot01211Nontorsion.lean) verify nonrepetition of reduced abscissae on the dyadic coordinate trace, with actual group realization still separate. [The cubic third-slope bound](QuartetThirdSlope.lean) proves the uniform bound on the physical step from the exact third-multiple equation. The integer short-counterexample result above supplies the lower bound under explicit inputs. The earlier record certificate now covers the corresponding finite slope model; the actual progression adapter remains open. The [early ingress](ThirdEarlyIngress.lean) puts a list of distinct rooted positions into the exact checked survey, derives the physical anchor from the canonical quartet shape, and proves both orientations impossible for the early records under the exact third-multiple slope relation. The [third projective gate](ThirdProjective.lean) derives the slope and square checks from one projective equation, and excludes that equation in the specified integer windows. The named `RecordBlock.Candidate` integration and the group-law identification of the actual third multiple remain open. [Tangent and secant formulas](ThirdChord.lean) establish the rational/projective identities, and [physical-root transport](ThirdPhysicalRoots.lean) proves the comparison on the same four positive roots. The link to the named affine point addition is not assumed by those computations. The [fixed-anchor addition formula](Pilot01211OddStep.lean) propagates signed coordinates without quotients on the $(0,1,2,11)$ pilot, conditional on genuine nonexceptional secants; the group operation on actual Mathlib points is not identified by this proof. [The signed trace to 31](Pilot01211Pure31.lean) verifies the nonexceptional guards through 30 using reduction modulo 61, not an independent Mathlib group realization. The [32-versus-12 obstruction](Pilot01211Order32Obstruction.lean) gives the exact count over the field with seven elements and a conditional contradiction to rational torsion; the reduction homomorphisms and injectivity on 32-torsion are still required.

| Range | Required input | Enumeration | Arithmetic |
|---|---|---|---|
| $5\le K\le8$ | `SmallCertificate` · span $t_K=7,12,15,22$ | **Table** · `Search.record_pass` checks four initial masks via `RecordBlock.pass`. | **Open** · `RecordBlock.Arithmetic table` |
| $9\le K\le12$ | Same table · $m_i\le12i$ | **Kernel** · [`RecordBlock.Candidate.nine_prefix`, `Candidate.exclude`](RecordBlocks.lean) reuse `Search.small_pass`. | **Open** · `RecordBlock.Arithmetic table` |
| $13\le K\le21$ | `Certificate 8 12` · 9 hits, $m_i\le12i$, span 96, $H_0=4600$ | **Table** · `Search.small_pass` proves `Search.check table 12 8 = true` for the exported rows. | **Open** · `Arithmetic 8 12 table` |
| $22\le K\le248$ | `Certificate 20 101` · 21 hits, $m_i\le101i$, span 2020, $H_0=4274$ | **Open** · `Search.check row 101 20 = true`. [`rank_window.cpp`](../../research/verification/rank_window.cpp) runs the search with 69 additional shapes tested before enumeration. | **Open** · `Arithmetic 20 101 row` |

[`replay_small.sh`](../../checks/replay_small.sh) runs the [exporter](../../checks/export_small.cpp) and [generator](../../checks/small.py) to create a temporary Lean file. `Search.splitFirst` checks the split by first positive offset. `pass1` through `pass12` use `decide +kernel`. `Search.joint_certificate` combines the record masks and the nine-hit result. Its two arguments are `Arithmetic 8 12 table` and `RecordBlock.Arithmetic table`. The original `Search.small_certificate` still accepts just the first. These generated declarations are checked separately from the library audit. The [opt-in stride-9 certificate](../../research/verification/tilted_short_window/README.md) checks four smaller walks with spans 11, 20, 29 and 63. Its alternative `Search.SixtyThree.exclude` still needs `Tilted.Safe` for actual square hits. The opt-in `Tilted.FrozenNinetySix.safe` checks conservative transfer from the frozen original table through 63; the old `RecordAccept` and `NineAccept` arithmetic callbacks and the physical anchor guards remain hypotheses. It does not change the certificate used by the final theorem or the large stride-101 search.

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

### A smaller original-stride record and search table

The [sparse short-window replay](../../research/verification/sparse_short_window/README.md)
keeps stride 12 and span 96. Lean checks the short-record walks and all
12 first choices in the nine-position walk on a table using 4,774
normalized excluded forms. The original $(0,1,2,11)$ shape is left
allowed in both orientations at every fitting scale. Neither arithmetic
field of `SmallCertificate` is obtained from these checks alone.

[The 0124 record ingress](Pilot0124RecordIngress.lean) preserves the
physical roots and orientation and restricts the fifth hit in span 7 to
three positions relative to the quartet. [The local descent data](Pilot0124LocalDescent.lean)
check the signed half construction and the modulo-eight square-class
filter. [The signed modular sieve](Pilot0124SignedSieve.lean) excludes
all five conservatively retained extra offsets for the odd-multiplier
range 3 through 107. [The trace and height bridge](Pilot0124TraceCompat.lean)
checks compatibility of the integer and reduced recurrences and applies
the sieve under its explicit signed slope and height-law hypotheses.
The [physical height cap](Pilot0124PhysicalHeight.lean) follows from
the two adjacent square hits and the ambient step bound $|q|\le2^{4000}$.
The remaining premises are the odd-multiple identity and the
geometric height inequality. This does not rule out the quartet itself, which
occurs in $49+120n$.
[Odd saturation arithmetic](Pilot0124SaturationArithmetic.lean)
checks the final square-divisor contradiction for the 0124 model,
provided odd division indeed produces integral translated points.
That arithmetic does not assert the required group/reduction link.

[The checked physical adapter](Pilot0124RecordToHeight.lean) connects
the same five roots to the height sieve in either orientation.
`no_0124_key_of_odd_trace_and_height` leaves only the odd trace identity
and geometric height inequality explicit; it is not a proof of
`RecordBlock.Arithmetic`.

[The recorded 300 row transfer](../../research/verification/adaptive_twentyone_fan/README.md#neighboring-live-prefix-ending-in-300)
checks 644 addresses and keeps a seven-hit control while excluding an
eight-hit continuation under the checked stride deadlines. It certifies
neither the arithmetic nor the complete large search.

[The 0126 ingress](Pilot0126RecordIngress.lean) fixes the curve and
relative sign and proves the congruences for its only two fifth
offsets. The third-orbit obstruction concerns one multiplier, not all
points on that curve. [The exact 0124 duplication divisor](Pilot0124DuplicationGcd.lean)
bounds the common divisor of the two projective duplication coordinates
by 9216 for a primitive input. It is one component of the height proof,
not the canonical height estimate.

The [two-slope window test](../../research/verification/two_slope_windows/README.md)
is an opt-in alternative to the final 21-hit stage. It proves the reduction
with three explicit local tests and verifies those tests on 288 historical
lists. It does not supply proof that all real windows pass the tests;
the original `Certificate 20 101` and its arithmetic remain unchanged.

The [0124 affine support](Pilot0124AffineSupport.lean) gives squared
and cubed reduced denominators and exact parity away from the
allowed primes. The [duplication size estimate](Pilot0124DuplicationSize.lean)
bounds the bit-height error in one doubling by 22 below and 11 above.
These are not the canonical-height multiplication or saturation
theorems. The [0135 ingress](Pilot0135RecordIngress.lean) treats both
orientations and excludes a fifth hit for the exact third multiple,
but not for all multiples.

The [odd-chord tests](../../research/verification/odd_chord/README.md)
give height-based multiplier filters on two fixed lists, conditional
on the explicit curve and determinant inputs. They do not replace
the main arithmetic field or prove coverage.

The [0124 signed classes](Pilot0124SignedClasses.lean) cover every rational
affine point off rational 2-torsion with one of eight sign-class triples.
The [0124 height telescope](Pilot0124HeightTelescope.lean) proves exact bounds
for iterated projective doubling; it does not identify that iteration with
an abstract multiplication law or prove odd saturation.
The [0146 model](Pilot0146PhysicalThird.lean) excludes the third-multiple
abscissa in the normalized nonbenchmark window, not the quartet itself.

The [symmetric 0358 cut](../../research/verification/adaptive_twentyone_fan/Symmetric358.md)
excludes one real shape in the 296 corridor. Its local arithmetic and
physical-index bridge are checked in Lean, but the rational-point
classification is still external to Lean.
[Reflected key rows](../../research/verification/two_slope_windows/ReflectKey.lean)
discharge the symmetry assumption for rows built from canonical keys,
not their physical arithmetic or coverage. Both final search certificates
remain unresolved.

The [0124 chord identities](Pilot0124ChordCancellation.lean) control which
chord numerator contains a given odd-prime divisor of the denominator.
An actual group-law and global height proof are still required.
The [0236 third-abscissa test](Pilot0236PhysicalThird.lean) checks both
orientations and all scales in a normalized nonbenchmark short list.
It adds the exact step-280 residue certificate and excludes the third
abscissa, not arbitrary multiples.

The [sorted-signs alternative](../../research/verification/sorted_signs/README.md)
provides a conditional route to reducing the large search to slope 90.
It does not change the theorem or certify search completeness.

For the [0124 pair of chords](Pilot0124ChordGcd.lean), reducing both
coordinate pairs gives a product of heights at least the input height
squared divided by 256. This is checked projective arithmetic, not a
global comparison with the canonical height or an odd-saturation proof.
The [0146 fifth-abscissa check](Pilot0146PhysicalFifth.lean) excludes an
extra square in a width-seven interval for the exact fifth abscissa.

The optional [01211 diagnostic](../../research/verification/record_arithmetic/README.md)
rules out nine hits for the literal next odd index 71; it neither assumes
nor proves that the actual group orbit exhausts every point. The
[slope-90 notes](../../research/verification/sorted_signs/README.md)
also give one true square-window control and its step-840 record obstruction.

The [0124 complementary height bound](Pilot0124ChordUpper.lean) caps
the product of reduced chord heights by 196 times the square of the
input height. The lower and upper bounds concern literal chord pairs,
not the abstract group operation or canonical height. The [0236 fifth
abscissa](Pilot0236PhysicalFifth.lean) excludes an extra square anywhere
in a containing width-96 interval, at every admissible scale.

The optional [01211 saturation frontier](../../research/verification/record_arithmetic/README.md)
separates signed squareclasses by parity and checks modular obstruction
data for seven odd primes. The group and completeness steps remain
explicit. The [slope-86 comparison](../../research/verification/sorted_signs/README.md)
needs the actual determinant threshold, and does not establish coverage.

The opt-in [fixed-core reconstruction](../../research/verification/core_reconstruction/README.md)
certifies all 1,054 required modular tests in Lean and excludes that one
20-position core in its short-record context. It requires all twenty
square hits; do not use it as a single-quartet arithmetic exclusion.

### Additional local search checks

The [positive-chart bit height](Pilot01211HeightBits.lean) makes the integer logarithm step explicit for $(0,1,2,11)$. Given the actual positive-chart recurrence, the norm bounds give $4b-24\le b'\le4b+18$; the verified step and explicit 32nd-coordinate seed give a two-sided telescope. This does not prove the elliptic-group identification, odd saturation or the final multiplier cap.

The [terminal 1912 certificate](../../research/verification/terminal_1912/README.md) concerns a different archived parent with first offset 1. Fourteen genuine square indices would force 367 distinct primes to divide the positive step; their product exceeds $2^{4000}$. The opt-in replay certifies this one cut without C++ row bits. Two genuine sibling terminals show why the cut does not close the parent.

[The first-offset-65 band certificate](../../research/verification/parent65_band/README.md) excludes the three choices 1536–1538 at the fixed 16-hit parent using only genuine squares and $0<q\le 2^{4000}$. One shared-prefix residue computation is reused across the three 17-hit cases. The genuine adjacent choice 1539 is not excluded. The check is opt-in, not a completeness or production row theorem.

[The 01211 height certificate](Pilot01211Height64.lean) and [the 0124 height certificate](Pilot0124Height64.lean) verify the exact 64th abscissas' bit heights, 3982 and 3992 respectively. Under the stated uniform comparison of actual doubled orbits, the odd-multiplier caps at bit bounds 4600 and 4274 are 67 and 65. The 0124 arithmetic uses the existing primitive-pair duplication errors and proves the result for its exact doubled coordinate recurrence. Neither result proves the remaining curve group comparison or generation of the signed orbit.

[The full 0124 scale replay](../../research/verification/quartet_0124/README.md) certifies the arithmetic of this one normalized shape in a nine-hit window, for all 24 scales and both orientations. The exact named terminal theorem is `StrongRudin.ThirdShortModel.Pilot0124NineRow.forbid_0124_all_scales`. The signed orbit identification and geometric multiplier cap are explicit premises; the replay does not certify the full table. Its six Lean modules are opt-in rather than default CI.

[The complete immediate interval at first offset 3](../../research/verification/parent3_interval/README.md) reconstructs the phase $q=120A$ from 15 actual square hits alone when $0<q\le 2^{4000}$. It classifies all 318 immediate choices in the stride-101 interval, with exactly six possible square hits, and does not depend on primitivity or quartet rows. This replay is opt-in and does not classify continuations beyond that interval.

For the small normalized shape $(0,1,2,4)$, [the torsion-chart reduction](Pilot0124TorsionReduction.lean) gives explicit square witnesses reducing every admissible signed class to the identity or $T$ up to the indicated torsion point. [The same-root chart](Pilot0124ActualHalf.lean) obtains a rational half of the displayed $P-T$ coordinate directly from the original four roots. [Coordinate descent](Pilot0124CoordinateDescent.lean) proves the actual secant and tangent endpoints, and [the non-doubling chart](Pilot0124NotDouble.lean) excludes a rational affine tangent double with the generator's abscissa. [The good-reduction counts](Pilot0124GoodPrimeArithmetic.lean) check the two finite groups' point counts; the odd-torsion conclusion still needs the genuine reduction injection. These are coordinate-level and conditional results, not the full elliptic-group generation or signed orbit theorem.

[The multiplication-height ingress](MultiplicationHeightIngress.lean) separates homogeneous Bézout content bounds from the needed comparison of two equal group coordinates via multiplication. It turns one lower and one upper map height estimate into the earlier uniform-orbit error premise. No multiplication-map height estimate is assumed proved by this adapter.

For the same first-offset-three parent, the [opt-in next layer and Short exclusion](../../research/verification/parent3_next_layer/README.md) classifies all 1,487 immediate ordered pairs through offset 1616. The 27 surviving pairs concern actual square hits, independently of any C++ masks; some extend to real 21-hit paths. The separate `no_contained_short_of_parent` excludes the entire parent when a stock of at least 15 hits contains it and obeys the weak benchmark quadratic span. This is not a pure search-path cut: the final `Short` witness must supply that containment and span.

For the 0124 curve, [inverse height descent](Pilot0124InverseHeightDescent.lean) strictly lowers the reduced rational-coordinate height whenever it exceeds 1018. The [terminal roster](Pilot0124TerminalRoster.lean) checks the 11 regular abscissa and absolute-ordinate triples inside the remaining height bound using Lean's kernel only. [Terminal coordinate moves](Pilot0124TerminalMoves.lean) identify both signs of each row with a two-torsion translation of a coordinate for the first, second, or third multiple of the fixed point, and compose the descent as `falls_to_base`. Interpreting the checked charts in the actual elliptic-curve group and using them in the physical signed-orbit premise remains separate. Neither final finite-search certificate is discharged by these modules.

[One aligned-phase replay for three archived parents](../../research/verification/aligned_phase_multiprefix/README.md) recovers a common relation from 15 shifted square positions, using one checked prime roster. It identifies the possible base and step, up to common square scale, for the archived prefixes with first offsets 52, 58 and 78. The shared phase yields a Short-span contradiction for any occurrence of the respective translated prefixes and at least 18 hits. The positive square-hit controls are retained; the result does not certify a bare search tag or coverage outside those prefixes.

[The 0124 chart-to-group interface](Pilot0124ChartGroupTransport.lean) composes the verified coordinate path into membership in the group generated by the fixed point and the two-torsion subgroup. It then uses the original four roots to derive an odd multiple of the fixed point from the direct half-chart, assuming the explicitly listed chart compatibility. Correctness of those charts in the concrete elliptic-curve group remains to be instantiated. [The signed height bound for 01211](Pilot01211SignedArch.lean) supplies the complementary archimedean lower bound for the component with abscissa between −20 and −9, without asserting multiplication-height comparison for the actual orbit.

[The standalone phase-49 replay](../../research/verification/phase49_cluster/README.md) uses one list of 15 common square positions to force a single phase relation at three distinct archived prefixes. After cancelling the common square scale, the normalized roots are in four residue classes modulo 30. Lean checks their sharp span bound and an attaining family, and excludes stock sizes at least 10 under the weak Short-span inequality. The archived square-hit controls remain valid without that span premise.

[The combined Short checker](../../research/verification/compact_short_replay/README.md) composes three square-only tags, the first-offset-three Short tag, and the aligned phase-one cluster. It verifies soundness of a successful root check using actual indexed square hits, ambient Short containment and span, and genuine arithmetic validity of the rows. No success of the full root check, phase-49 tag integration, or conversion from the final Mathlib Short witness is claimed. [The reduced negative-height estimate](Pilot01211SignedReducedHeight.lean) combines the signed lower bound and the uniform primitive content bound without relying on a positive abscissa.

[The standalone step-840 replay](../../research/verification/q840_phase289/README.md) classifies two archived prefixes with different first offsets using one common sixteen-hit core. The new rank obstruction covers all six unit-square phases modulo 840; the exact shared base/step classification is proved only for the two actual parents. Under the weak Short span it excludes either translated family for at least ten hits; the bare square-hit controls remain genuine.

[Compact Short replay](../../research/verification/compact_short_replay/README.md) now also includes a Phase49 core-containment tag and the verified composition of stride-101 first offsets into five disjoint ranges. The matching replay checks for those five ranges are not provided, and no unconditional raw-row cut is asserted.

[Signed primitive duplication height](Pilot01211SignedHeight.lean) treats both real components. The fixed-point [chord polynomial content](Pilot01211ChordPrimitiveBound.lean) and [raw coefficient lower bound](Pilot01211ChordArchLower.lean) prepare a paired-height estimate on 01211 without assuming the point law or factorization of the two actual chord roots.

[The archived step-24 control](../../research/verification/row89_step24/README.md) uses one exact 15-hit prefix to force its base-to-step ratio, so it excludes the translated prefix in a primitive non-24 progression. A separate rank argument shows that the weak span alone permits the standard benchmark equality phase, and the actual 74-hit model realizes the archived row. No bare-square tag may discard that model.

[The compact replay](../../research/verification/compact_short_replay/README.md) optionally composes the step-840 core with the earlier phase cuts and the five stride-101 shards. The step-24 control remains separate because it needs the additional primitive non-24 premise. [Chord product content](Pilot01211ChordProductContent.lean) establishes integral scale for primitive rational factors. [The paired-height lower bound](Pilot01211ChordPairedHeight.lean) applies once the normalized factors of the fixed-point chord polynomial have been identified; the group-law identification is not proved here.

The optional [first-offset-67 replay](../../research/verification/first67_step840/README.md)
excludes both named 16-hit parents (historical rows 268–271) using
their common 15-hit core and the step-840 span bound. It does not
cover the whole first-offset-67 subtree. The separate
[row-89 extension](../../research/verification/compact_short_replay/Row89ExtendedShards.lean)
adds the earlier step-24 cut to the five-shard witness theorem for a
primitive progression with step different from 24. It still takes all
five passes and the actual witness as hypotheses.

The [two-sided chord bound](Pilot01211ChordActualHeights.lean) for
the fixed 01211 curve is proved for actual rational chord
coordinates at the anchor `(2,22)`. In reduced coordinate heights
it gives `H(x)^2 ≤ 123904 H(x+)H(x−)` and
`H(x+)H(x−) ≤ 66248 H(x)^2`. No elliptic-curve orbit or multiplier
bound follows without additional group-law and height arguments.

The [optional early-mask replay](../../research/verification/first_mask0145/README.md)
checks divisibility by 6,240,360 in the 01245 mask and the
physical 0145 reduction. Eliminating that mask at every step still
uses the rational-point bound for its elliptic curve; it does not
eliminate the exact-span-seven mask 01247.
