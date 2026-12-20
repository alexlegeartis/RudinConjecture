# A sharper bound on the starting value in the unresolved Rudin regime

**Unconditional estimate.** Suppose `A,q>0`, `gcd(A,q)=1`, and `A+qn` is a square at `k≥3` distinct indices in `[0,M]`. Write `g=gcd(q,2)`. Then
```
A ≤ (g^(1−1/(k−1))/4) q^(1+1/(k−1)) M².
```
For the normalized minimal-counterexample regime in the [working notes](../WORKING.md), this implies the simpler bound `A < q^(50/49) M`. This is a substantial improvement on the power `11/9` in the [three-window argument](three-window-curvatures.md) in the unresolved regime. It is a bound on `A`, not on `q`. It does not compute the constant in Theorem B.

## Proof

Put `Q=q/g`, and let `R` be the span of the positive roots. For each primary factor of `Q` the roots are in two signed classes, as in the weighted CRT proof. At the prime 2 one loses at most one power by passing from `q` to `Q`. For a pair of roots, every primary factor with identical signs divides their nonzero difference. The product of these factors is at most `R`.

For one primary factor and `k` roots, at least `k(k−2)/4` unordered pairs have identical signs: there are at most `k²/4` pairs with different signs. Weight the count of identical pairs by the logarithm of the primary factor and sum over factors. Comparing with the preceding bound for each pair gives
```
binom(k,2) log R ≥ (k(k−2)/4) log Q,
R² ≥ Q^((k−2)/(k−1)).
```
On the other hand the difference of the two endpoint squares is at most `qM`, and their sum of roots is at least `2√A`, so `R≤qM/(2√A)`. These inequalities give the stated estimate.

For the simplified exponent use the existing bounds in the normalized minimal-counterexample regime: `k≥53`, `M<3k²/8`, `log q>7218`, and for `k≥500` the determinant estimate gives `log q>7220+8(k−500)`. Since `g≤2`, the prefactor is at most `1/2`. It suffices to bound
```
1/(k−1) + log(M/2)/log q < 1/49.
```
For `53≤k≤60` use `1/(k−1)≤1/52` and `log(M/2)<8`. For `61≤k<500` use `1/(k−1)≤1/60` and `log(M/2)<12`. Finally, for `k≥500` the function `log(3k²/16)/(3220+8k)` decreases: the numerator of its derivative is `6440/k+16−8 log(3k²/16)<0` there. The upper bound `1/499+12/7220` suffices.

The arithmetic in these last comparisons is checked by [plotkin_onset.py](../verification/plotkin_onset.py). The earlier CRT argument used the span inequality `R²≤qM` to bound the number of hits for restricted steps; retaining the more informative bound `R≤qM/(2√A)` gives the new onset estimate instead.
