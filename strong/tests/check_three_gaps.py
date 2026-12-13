#!/usr/bin/env python3
"""Check the factorization and fourth-degree identity in three-gaps.tex."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import gcd, prod

from check_window import upper

if not __debug__:
    raise SystemExit("Run this verifier with assertions enabled.")


def factors(n):
    p = 2
    while p*p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                e += 1
                n //= p
            yield p, e
        p += 1
    if n > 1:
        yield n, 1


def valuation(n, p):
    assert n
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


# Column j of one of these two rows tells which of the three upper
# factors contain a prime assigned to a_j or b_j.
CODES = ((7, 1, 2, 4), (0, 6, 5, 3))
J = range(4)


def split(u, v):
    g = gcd(*u, *v)
    z = u[0]*v[0]//g**2
    assert all(x*y == z*g*g for x, y in zip(u, v))
    by_code = [1]*8
    for p, e in factors(z):
        f = [valuation(x//g, p) for x in u]
        assert any(t in (0, e) for t in f)
        for k in range(e):
            mask = sum((h > k) << t for t, h in enumerate(f))
            by_code[mask] *= p
    a, b = [[by_code[c] for c in row] for row in CODES]
    assert all(gcd(x, y) == 1 for x, y in zip(a, b))
    assert prod(a)*prod(b) == z
    for i, t in enumerate([1, 2, 3]):
        assert u[i] == g*prod(a[j] if j in (0, t) else b[j] for j in J)
        assert v[i] == g*prod(b[j] if j in (0, t) else a[j] for j in J)
    return a, b, g


def check(xs, ys, r, gap, Q):
    assert all(y*y-x*x == 4*Q*gap for x, y in zip(xs, ys))
    u = [(y+x)//2 for x, y in zip(xs, ys)]
    v = [(y-x)//2 for x, y in zip(xs, ys)]
    a, b, g = split(u, v)
    z = [x*y for x, y in zip(a, b)]
    Z = prod(z)
    assert gap % (g*g) == 0 and Z == Q*(gap//(g*g))
    for p, e in factors(Q):
        assert sum(x % p == 0 for x in a+b) == 1
    m = [[0]*4 for _ in J]
    for i, j in combinations(J, 2):
        numerator = gap*((a[i]*b[j])**2-(a[j]*b[i])**2)
        denominator = Z//(z[i]*z[j])
        assert numerator % denominator == 0
        m[i][j] = numerator//denominator
        m[j][i] = -m[i][j]
        assert 0 < abs(m[i][j]) <= 4*gap*(r[-1]-r[0])
        assert (m[i][j] > 0) == (i == 0)
    for i, j in combinations([1, 2, 3], 2):
        assert m[0][6-i-j]*m[i][j] == 4*gap*(r[i-1]-r[j-1])
    R = prod(y-x for x, y in combinations(r, 2))
    c = [prod(abs(m[j][k]) for j, k in combinations(J, 2)
              if i not in (j, k)) for i in J]
    assert all(1 <= s <= 64*gap**3*R for s in c)
    assert prod(c) == (64*gap**3*R)**2
    for k in range(5):
        val = sum((-1)**i*c[i]*a[i]**(2*k)*b[i]**(8-2*k) for i in J)
        assert val == 64*R*{0: -prod(b)**2, 4: prod(a)**2}.get(k, 0)
    # Check the three-term linear equations independently of the moments.
    for i, j, k in combinations(J, 3):
        for h in (a, b):
            assert (m[j][k]*z[i]*h[i]**2+m[k][i]*z[j]*h[j]**2
                    +m[i][j]*z[k]*h[k]**2 == 0)
    return g


def benchmark(k):
    return ((3*k*k-4*k+1) if k % 2 else (3*k*k-2*k))//8


def gaps():
    # The excess is bounded below by the quadratic in Section 1.
    for k in (53, 54, 55):
        t = 3*k-10
        assert t*(6*k-21)-t*(t-1) == t*t
        assert 8*benchmark(k) <= 3*k*k-2*k
        assert 8*t*t-21*(3*k*k-2*k) == 9*k*k-438*k+800 > 0
    assert 18*53 > 438
    assert 1-Fraction(15, 52)-Fraction(16, 25) > Fraction(7, 100)
    assert 60*upper(500) < 375 < Fraction(7, 100)*7218
    assert Fraction(60, 500) < Fraction(7, 100)*8


def examples():
    total = shared = common = overlapping = 0
    for q in range(24, 2401, 24):
        residues = defaultdict(list)
        for x in range(1, 400):
            if gcd(x, q) == 1:
                residues[x*x % q].append((x*x//q, x))
        for hits in residues.values():
            if len(hits) < 4:
                continue
            work = defaultdict(list)
            for (s, x), (t, y) in combinations(hits, 2):
                work[t-s].append((s, x, y))
            for d, pairs in work.items():
                for trip in combinations(pairs[:5], 3):
                    r, xs, ys = zip(*trip)
                    g = check(xs, ys, r, d, q//4)
                    total += 1
                    shared += gcd(d, q) > 1
                    common += g > 1
                    overlapping += len(set(xs + ys)) < 6
    assert shared and common and overlapping
    print(f"Checked {total} three-gap configurations, including {shared} "
          f"with gcd(d,q)>1, {common} with g>1 and {overlapping} overlaps.")


if __name__ == "__main__":
    gaps()
    examples()
