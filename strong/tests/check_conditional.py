#!/usr/bin/env python3
"""Numerical inequalities in conditional-rudin.tex, with rational bounds.

This checks the scalar estimates independently of the global hypothesis and
the large quartet computation. It needs only the Python standard library.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "notes"))
from check_step import D, hi, lo  # noqa: E402


def lower(n):
    return F(lo(n), D)


def upper(n):
    return F(hi(n), D)


PRIMES = [
    p for p in range(2, 20001) if all(p % i for i in range(2, isqrt(p) + 1))
]
A, B, GAMMA = F(102, 100), F(17, 1000), F(104, 100)
H = 503


@lru_cache(None)
def error(p, c):
    if p > c + 1:
        return F(0)
    # Once p**n >= n*c the expression stays nonpositive as n grows.
    value = F(0)
    n = 1
    while p**n < n * c:
        value = max(value, n - F(p**n, c))
        n += 1
    return F(1, p - 1) + value


def auxiliary_primes():
    choices = [p for p in PRIMES if p >= 241]
    short = [p for p in choices if p <= H]
    assert len([p for p in PRIMES if p < 241]) <= 55
    assert upper(4) + 20 < 4 * lower(241)
    assert upper(20000) < 10
    for d in range(1, 501):
        assert sum(pow(-d, p // 2, p) == p - 1 for p in short) >= 12
        assert sum(pow(-d, p // 2, p) == p - 1 for p in choices) >= 1000
    # y/2 - log(4000*(61+3y/5)) - (60+3y/5)*log(2).
    assert 500 > upper(4000 * 661) + 660 * upper(2)
    assert F(1, 2) > F(3, 5) * (F(1, 661) + upper(2))
    assert 3 + 3 * upper(4) / lower(241) < 5
    assert 3 / lower(241) < F(3, 5)
    # Replacing l^2+l-12 by l^2 gives simple upper bounds.
    assert 1 + F(4, 241) + F(12, 241**2) < A
    assert 4 * F(1, 241) < B
    assert 1 + F(9, 241) < GAMMA
    assert F(1, 2) - F(3, 8) * GAMMA == F(11, 100)


def exceptional_primes():
    # Bound pi by 22/7 and include the rounding allowance c_p.
    base = (
        F(hi(22, 7), D)
        + 11 * upper(2)
        + upper(1536 * H)
        + F(5, 2) * upper(3)
        + upper(192 * H)
        + (4 + F(1, 240)) * upper(H)
    )
    extra = upper(6 * H) + sum(
        upper(p) / (p - 1) for p in PRIMES if 5 <= p <= 12 * H + 1
    )
    assert A * base + B * extra < 65
    assert upper(1000 * 100) - 10 < lower(11)  # 50*20/e^10 < 0.11


def select_pivots():
    x = sum(error(p, 6 * H) * upper(p) / p for p in PRIMES if p >= 5)
    y = sum(error(p, 6 * H) * upper(p) for p in PRIMES if p >= 5)
    assert x < F(813, 100) and y < 1503
    assert sum(lower(p) for p in PRIMES if 5 <= p <= 500) > 472
    assert 1 - F(500, 3018) > F(5, 6)
    for k, span, bound in [
        (13, 154, 260),
        (22, 1536, 155),
        (65, 2872, 105),
        (360, 800000, 26),
    ]:
        count = k - 1 if k < 65 else F(43 * k, 64) - 8
        # The average bound decreases within each range.
        assert (F(813, 100) * k + 3006) / count < bound
        assert F(6, 5) * bound + 28 * upper(span) < 472
    k = 100001
    assert (F(813, 100) * k + 3006) / (k - 3 - F(k, 73)) < 22
    assert F(5, 2) * upper(5) - 16 * lower(2) < -7


def gap_cost(v):
    remaining = F(v, 2)
    total = F(0)
    for p in PRIMES[2:]:
        amount = min(remaining, upper(p))
        remaining -= amount
        total += amount * error(p, 12 * H)
        if remaining == 0:
            break
    assert remaining == 0
    return total


def final_comparison():
    # First K, span cap, log span cap, log V cap, G, P, RHS cap, LHS floor.
    rows = [
        (13, 154, F(504, 100), 44, 56, 260, 259, 285),
        (22, 1536, F(734, 100), 67, 77, 155, 255, 285),
        (65, 2872, 8, 73, 83, 105, 247, 285),
        (360, 4000, F(83, 10), 76, 85, 26, 221, 227),
        (501, 800000, F(136, 10), 129, 120, 26, 289, 316),
        (100001, None, 40, 400, 253, 22, 593, 11000),
    ]
    for k, span, log_span, v, g, cost, cap, floor in rows:
        if span is not None:
            assert upper(span) < log_span and 10 * log_span - 7 <= v
        assert gap_cost(v) < g
        rhs = (
            65
            + F(4, 3) * upper(H)
            + (GAMMA / 2 + F(1, 96)) * v
            + log_span
            + A * g
            + F(3, 8) * A * cost
        )
        if k < 360:
            x = 3750 * lower(2)
        elif k <= 100000:
            x = F(23 * k, 4)
        else:
            x = k
        assert rhs < cap < floor < F(11, 100) * x


if __name__ == "__main__":
    auxiliary_primes()
    exceptional_primes()
    select_pivots()
    final_comparison()
    print("All scalar comparisons in conditional-rudin.tex passed.")
