#!/usr/bin/env python3
"""Exact finite-place examples for notes/pivot-abc.md (standard library)."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd
from random import Random


if not __debug__:
    raise SystemExit("Please run with assertions enabled.")

PAIRS = tuple(combinations(range(4), 2))
MATCHINGS = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))
SIGNS = tuple((1,) + s for s in product((1, -1), repeat=3))


def remove(n, p):
    assert n
    j = 0
    while n % p == 0:
        j += 1
        n //= p
    return j, n


def prime_support(n):
    n = abs(n)
    assert n
    p = 2
    while p * p <= n:
        if n % p == 0:
            yield p
            n = remove(n, p)[1]
        p += 1 if p == 2 else 2
    if n > 1:
        yield n


def field_data(ds, p):
    """Local squareclasses of D_i D_4 generate the extension.

    The normalized discriminant exponent is the mean of the conductor
    exponents of the quadratic characters, including the trivial one.
    """
    if p != 2:
        e = 2 if len({remove(d, p)[0] % 2 for d in ds}) > 1 else 1
        return e, 1 - F(1, e)
    classes = {(0, 1)}
    for d in ds[:3]:
        r, u = remove(d * ds[3], 2)
        classes |= {((r + s) % 2, u * w % 8) for s, w in classes}
    e = len(classes) // (2 if (0, 5) in classes else 1)
    disc = sum(3 if r else 2 if u % 4 == 3 else 0 for r, u in classes)
    return e, F(disc, len(classes))


def check_local(xs, ds, p, counts):
    # Work in doubled valuations so that ramified differences are integral.
    t = remove(xs[4], p)[0]
    r = [remove(d, p)[0] for d in ds]
    R = sum(r)
    g = {(i, j): remove(ds[i] - ds[j], p)[0] for i, j in PAIRS}
    G = sum(g.values())
    e, disc = field_data(ds, p)
    ly = [2 * remove(x, p)[0] - u for x, u in zip(xs, r)]
    changes = {}
    for i, j in PAIRS:
        # v((Y_i-Y_j)(Y_i+Y_j)).
        a = 2 * t + g[i, j] - r[i] - r[j]
        low = min(ly[i], ly[j])
        if ly[i] == ly[j] and p == 2:
            low = min(low + 2, a)
        high = 2 * a - low
        assert high >= low
        if ly[i] != ly[j]:
            assert high == low
        changes[i, j] = low, high

    # For equal-size roots the larger valuation occurs when the unit parts
    # agree up to sign, mod p for p odd and mod 4 for p=2. This partitions
    # the roots into classes with a consistent orientation in each class.
    # Initial orientations drop out of the average over the eight signs.
    total_spread = nontrivial = 0
    for s in SIGNS:
        vals = [sum(changes[i, j][s[i] == s[j]] for i, j in pair)
                for pair in MATCHINGS]
        a, b, c = sorted(vals)
        assert a == b
        assert (c - a) * e % 2 == 0
        nontrivial += int(a < c)
        total_spread += c - a
    H = F(total_spread, 48)
    conductor = F(nontrivial, 8 * e)
    # Both sides are affine in alpha. The two endpoints suffice.
    for alpha in (F(1), F(4, 3)):
        lhs = H - alpha * (conductor + disc)
        rhs = (4 - 3 * alpha) * t / 8
        rhs -= F(alpha * R, 2) + (alpha - F(1, 3)) * G / 2
        if p == 2:
            rhs -= F(1, 2)
        assert lhs >= rhs, (xs, ds, p, alpha, lhs, rhs)
    if p == 2:
        counts["dyadic", e] += 1
    elif R >= 2:
        counts["large R", 2 * t > max(r)] += 1
    else:
        counts[R, t > 0] += 1


def main():
    rng = Random(137)
    counts = Counter()
    samples = 0
    for q, x0 in ((24, 1), (60, 7), (120, 11), (840, 13), (945, 17)):
        assert gcd(q, x0) == 1
        roots = [x for x in range(1, 6000, 2) if (x*x - x0*x0) % q == 0]
        for size in (10, len(roots)):
            for _ in range(10):
                roots5 = rng.sample(roots[:size], 5)
                for k, b in enumerate(roots5):
                    xs = roots5[:k] + roots5[k+1:] + [b]
                    ds = [(b*b - x*x) // q for x in xs[:4]]
                    assert all(x*x == b*b - q*d for x, d in zip(xs, ds))
                    support = {2, *prime_support(b)}
                    for d in ds + [ds[i] - ds[j] for i, j in PAIRS]:
                        support.update(prime_support(d))
                    for p in support:
                        check_local(xs, ds, p, counts)
                    samples += 1
    assert set(counts) == {
        ("dyadic", 1), ("dyadic", 2), ("dyadic", 4),
        ("large R", False), ("large R", True),
        (0, False), (0, True), (1, False),
    }, counts
    # Exact constants in the final five-point Vandermonde estimate.
    assert 5**2 * 3**2 * 21 * 2**20 < 4 * 38416**2
    assert 5**4 > 2**9
    print(f"Pivot checks passed for {samples} pivots and "
          f"{sum(counts.values())} local examples in {len(counts)} cases.")


if __name__ == "__main__":
    main()
