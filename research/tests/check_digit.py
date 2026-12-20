#!/usr/bin/env python3
"""Independent group-law and recurrence checks for quartet-digit.md."""

from fractions import Fraction
from functools import cache
from itertools import combinations
from math import gcd, isqrt, prod
from random import Random

if not __debug__:
    raise SystemExit("Run this verifier with assertions enabled.")


def v2(n):
    assert n
    return (n & -n).bit_length() - 1


def invariants(ds):
    b, c, d = ds
    delta = b * c * d
    s = b + c + d
    a = b * c + c * d + d * b
    u = 4 * a - s * s
    v = s * u - 8 * delta
    if delta % 2:
        assert u % 8 == 3 and v % 2 == 1
    assert v == (b + c - d) * (b - c + d) * (c + d - b)
    return delta, a, delta * s, u, v


def division(ds, mod=None):
    """Normalized W_m, without division by the coordinates of the point."""
    delta, _, _, u, v = invariants(ds)

    @cache
    def w(m):
        # Remove delta^((m^2-1)/4) at odd m, 2 delta^(m^2/4) otherwise.
        if m < 5:
            return [0, 1, 1, u, 2 * v][m]
        t = m // 2
        if m % 2:
            l = w(t + 2) * w(t)**3
            r = w(t - 1) * w(t + 1)**3
            z = l - 16 * delta * r if t % 2 else 16 * delta * l - r
        else:
            z = w(t) * (w(t + 2) * w(t - 1)**2 - w(t - 2) * w(t + 1)**2)
        return z % mod if mod else z

    def pair(m):
        assert m % 2 == 1
        return w(m)**2, -4 * w(m - 1) * w(m + 1)

    return pair


def multiples(ds, stop):
    """Use only the chord and tangent formulas over the rationals."""
    delta, a, b, _, _ = invariants(ds)
    x, y = Fraction(0), Fraction(delta)
    for m in range(1, stop + 1):
        assert y*y == x**3 + a*x*x + b*x + delta**2
        if m % 2:
            yield m, x / delta
        if m < stop:
            slope = b / (2 * y) if m == 1 else (y - delta) / x
            x = slope*slope - a - x
            y = -delta - slope*x


def correction(ns):
    # All gaps have absolute value < 18.
    assert max(ns) - min(ns) < 18
    D = 1
    for p in (3, 5, 7, 11, 13, 17):
        pairs = [j - i for i, j in combinations(ns, 2) if (j - i) % p == 0]
        if len(pairs) == 2:
            if any(d % (p*p) == 0 for d in pairs):
                return None
            D *= p
    return D


def congruences(ds, m, a, q):
    _, _, _, u, v = invariants(ds)
    e = v2(m*m - 1)
    assert v2(q) == e == v2(a - 1)
    assert (q + v * (m*m - 1)) % (16 << e) == 0
    modulus = 32 if e == 3 else 16
    assert (v * (a - 1) + (u*u - 1) // 8 * q) % (modulus << e) == 0


def check_exact():
    seen, pairs, steps = 0, 0, set()
    for points in combinations(range(1, 18), 3):
        if gcd(*points) != 1 or sum(points) % 2 == 0:
            continue
        ns = (0, *points)
        D = correction(ns)
        if D is None:
            continue
        pivot, = [i for i in ns if all((j - i) % 2 for j in ns if j != i)]
        ds = tuple(j - pivot for j in ns if j != pivot)
        _, _, _, u, v = invariants(ds)
        pair = division(ds)
        for m, slope in multiples(ds, 17):
            a, q = pair(m)
            assert slope == Fraction(q, a)
            if m == 1:
                continue
            congruences(ds, m, a, q)
            g = gcd(a, q)
            assert g == D**((m*m - 1)//4)
            x, y = a // g, q // g
            for d in (0, *ds):
                z = x + d*y
                assert z > 0 and isqrt(z)**2 == z
            w = (D*D - 1)//8
            rhs = ((u*u - 1)//8 - w + 4*w*w) * pow(v, -1, 16) + w*w*(y//2)
            assert (1 - x - rhs*y) % (16 << v2(y)) == 0
            seen += 1
            pairs += D > 1
            if abs(y) <= 1000:
                steps.add(abs(y))
    assert seen > 2000 and pairs > 200 and 24 in steps
    print(f"Compared {seen} rational odd multiples, {pairs} with odd-prime correction.")


def check_high():
    rng = Random(5463)
    count = 0
    for _ in range(20):
        ds = rng.sample(range(-511, 512, 2), 3)
        pair = division(ds, 1 << 144)
        for k in (2, 3, 4, 5, 6, 8, 11, 22, 33, 72, 128):
            for j in (1, 3, 5, 7):
                m = 1 + (j << k)
                congruences(ds, m, *pair(m))
                count += 1
    print(f"Verified the binary congruences on {count} additional multiples.")


if __name__ == "__main__":
    check_exact()
    check_high()
