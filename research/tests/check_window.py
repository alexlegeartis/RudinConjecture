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
    for k in range(22, 430):
        assert threshold(k) <= 169 * (k - 20)
    # Smaller standalone calculation of rank one only.
    for k in range(22, 220):
        assert threshold(k) <= 90 * (k - 20)
    assert 10**562 < prod(PRIMES[:216]) < 2**3198


def determinant(k, start, slope=F(23, 2)):
    # Rank bound for the sign columns. The ratio increases for k >= 220.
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
    assert F(k - 1, k) * u > start > slope * k
    assert 3 * (k - 13) - 5 >= F(5 * k, 2)
    assert 2 * lower(5 * k, 2) - (upper(k) + F(101, 100)) / 9 - F(20, k) > slope


def falsifiable():
    # h <= d+r+1+c sqrt(h), c >= 0. Absorb h/6 by completing a square.
    # After multiplication by 6/5 the additive term is (6+9 c^2)/5.
    assert F(6 + 9 * 4**2, 5) == 30
    assert F(6 + 9 * 41, 5) == 75
    # Alternative using h/8, c=4. Bound h below and d+r above separately.
    x_coeff = 7 * F(1, 2) - 8 * F(3, 8)
    assert 2 * (7 * F(5, 4) + 8 * 5) / x_coeff == 195
    assert 2 * 8 * (1 + 4**2 * 8 // 4) / x_coeff == 1056
    determinant(220, 2205, F(10))
    for k in range(13, 221):
        assert 195 * upper(3*k*k, 2*(k-5)) + 1056 < 2193
    assert 3200 * lower(2) > 2218 > 2205 > 2193
    assert F(195, 220) < 10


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


def wide():
    # Optional extension in wide-window.md.
    assert sum(2 * 169 - b for b in range(1, 170)) == 42757
    assert 5226 > 7500 * upper(2)
    assert 2**7498 > 10**2257
    assert F(9 * 21, 38416**2) * F(8, 5)**20 < F(1, 24)**2
    assert 20 * lower(12) > 49
    for k in range(13, 431):
        logq = 7500 * lower(2) if k < 430 else 5226
        log_length = upper(15 * k * k, 8 * (k - 5))
        assert 180 * (upper(5) + 4 * log_length) < logq
        assert 200 * upper(k) + 4000 + (50 if k < 80 else -49) < logq
    assert F(720, 430) < F(23, 2)
    # Real embeddings and the finite j-height in real-parameters.tex.
    assert 16 * F(5, 4)**2 <= 25 < 32
    assert 4 * 32 * 64**2 == 2**19
    assert 2**8 * 2**38 * 4 == 2**48
    assert F(20, 3) + F(4, 3) == 8
    assert 7500 * lower(2) / 4 - 47 * upper(3 * 430**2, 8) > 770
    assert 770 == 7 * 110 and F(7*430, 4) < 770
    assert F(23, 8) - F(94, 430) > F(7, 4)
    assert upper(144) < 5
    assert 8 * (1 + 2 * 47) == 760 < 770


if __name__ == "__main__":
    ballot()
    determinant(360, 4183)
    determinant(430, 5226)
    assert 7500 * lower(2) > 4183 > 1816 * upper(10) + upper(4)
    heights()
    wide()
    falsifiable()
    print("Verified prefix bounds, determinants, heights and the falsifiable abc reduction.")
