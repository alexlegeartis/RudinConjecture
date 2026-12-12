#!/usr/bin/env python3
"""Exact scalar bounds for strong-reductions.tex and rank-window.md.

The elliptic curve computation and the associated combinatorial search are
separate C++ checks. All logarithms here are bounded using rational numbers.
"""

from fractions import Fraction as F
from math import isqrt, prod
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Run this verifier with assertions enabled.")

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "notes"))
from check_step import D, hi, lo  # noqa: E402

PRIMES = [
    p for p in range(2, 3001) if all(p % i for i in range(2, isqrt(p) + 1))
]


def lower(a, b=1):
    return F(lo(a, b), D)


def upper(a, b=1):
    return F(hi(a, b), D)


def threshold(k):
    if k % 2:
        return (3 * k * k - 4 * k + 1) // 8
    return (3 * k * k - 2 * k) // 8


def ballot():
    assert threshold(12) == 51 and threshold(13) > 52
    assert max(threshold(k) - 1 for k in range(13, 22)) == 154
    assert 4 * prod(PRIMES[:18]) > 4 * 10**23
    for k in range(22, 360):
        assert threshold(k) <= 144 * (k - 20)
    # Smaller standalone calculation of rank one only.
    for k in range(22, 220):
        assert threshold(k) <= 90 * (k - 20)
    assert 10**562 < prod(PRIMES[:216]) < 2**3198


def determinant(k=360):
    # Rank bound for the sign columns. The ratio increases for k >= 360.
    assert prod(PRIMES[:20]) >= 20**20
    assert F(k - 4, k) * lower(k - 4) > F(96, 100) * upper(k)
    assert 4 < 5 * F(96, 100)**2
    # Size of the determinant, using the smallest k-15 odd primes.
    chosen = PRIMES[1:k-14]
    assert len(chosen) == k - 15
    u = (
        2 * sum(lower(p) for p in chosen)
        - F(k, 9) * upper(k)
        - 10 * upper(3 * k**2, 8)
    )
    assert F(k - 1, k) * u > 4183 > F(23 * k, 2)
    assert 3 * (k - 13) - 5 >= F(5 * k, 2)
    assert 2 * lower(5 * k, 2) - (upper(k) + F(101, 100)) / 9 - F(20, k) > F(23, 2)
    assert 7500 * lower(2) > 4183 > 1816 * upper(10) + upper(4)


def heights():
    # Verify the bound for a five-point Vandermonde after scaling by K.
    # The maximum on [0,1] is 3*sqrt(21)/38416.
    square = F(9 * 21, 38416**2)
    assert square * 2**20 < F(2, 5)**2
    assert square * F(5, 2)**20 < 4**2
    assert F(2, 5) * lower(5, 2) > upper(2) / 2
    assert 20 * upper(8) < 50
    for k in range(13, 361):
        logq = 7500 * lower(2) if k < 360 else 4183
        log_length = upper(15 * k * k, 8 * (k - 5))
        assert 150 * (upper(5) + 4 * log_length) < logq
        assert 200 * upper(k) + 3000 + (50 if k < 20 else 0) < logq
    # Both upper bounds grow more slowly than the determinant bound.
    assert F(600, 360) < F(23, 2)


if __name__ == "__main__":
    ballot()
    determinant()
    heights()
    print("Verified the prefix, determinant and two height comparisons.")
