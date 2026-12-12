#!/usr/bin/env python3
"""Verify the quartic reduction. Only standard Python is needed."""

from fractions import Fraction as F
from itertools import combinations
from math import comb, gcd, isqrt, prod
from random import Random

from check_window import lower, upper

if not __debug__:
    raise SystemExit("Run this verifier with assertions enabled.")


class Polynomial(dict):
    # Sparse polynomials with integer coefficients. Monomials are sorted
    # tuples of variable indices. The empty tuple represents 1.
    def __add__(self, other):
        result = Polynomial(self)
        for key, value in other.items():
            result[key] = result.get(key, 0) + value
        return result

    def __neg__(self):
        return Polynomial((key, -value) for key, value in self.items())

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if isinstance(other, int):
            return Polynomial((key, other*value) for key, value in self.items())
        result = Polynomial()
        for a, va in self.items():
            for b, vb in other.items():
                key = tuple(sorted(a+b))
                result[key] = result.get(key, 0) + va*vb
        return result

    __rmul__ = __mul__

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 1
        return prod([self]*n)


def polynomials():
    rays = [
        (0, 0, 1, 0, 0), (0, 0, 0, 1, 0), (0, 0, 0, 0, 1),
        (1, 0, 0, 2, 0), (1, 0, 0, 0, 1), (0, 1, 0, 1, 0),
        (0, 2, 0, 0, 1),
    ]
    for x, y, z, u, v in rays:
        assert 2*x + y <= u + 2*v
    gaps = [Polynomial({(j,): value for j, value in enumerate(col) if value})
            for col in zip(*rays)]
    b = [sum(gaps[:i], Polynomial()) for i in range(1, 6)]
    s1, s3, s4 = (sum((prod(t) for t in combinations(b, j)), Polynomial())
                  for j in (1, 3, 4))
    a = b[2]*b[3]*b[4]
    w = 5*b[4]+3*gaps[2]
    # R=3/10*(w/5)^3=3w^3/1250.
    inequalities = [
        ((1250*s3+3*w**3)**2 - 1250**2*s1**2*s4, 6),
        (16*s1**2*s4 - 25*(s3-a)**2, 6),
        (12*w**3 - 1250*(5*a-s3), 3),
    ]
    for p, degree in inequalities:
        assert all(len(key) == degree for key in p)
        assert all(value >= 0 for value in p.values())
        print(f"Degree {degree}: {comb(6+degree, degree)} coefficients, "
              f"{sum(x>0 for x in p.values())} positive, none negative.")


def scalar():
    # The window is bounded by U(k) = 21 k^2 / (10 (k-5)).
    for k, w, multiplier in [(220, 2205, 240), (360, 4183, 420),
                             (430, 7500*lower(2), 512), (500, 6296, 600)]:
        u = F(21*k*k, 10*(k-5))
        assert u > 400
        assert F(100, 400) < F(301, 1000)
        assert F(3, 10) + F(3, 400**2) < F(301, 1000)
        logu = upper(u.numerator, u.denominator)
        cost = 1+3*logu-lower(1000, 301)
        assert 2*w - logu - upper(200)/2 > multiplier*cost
        assert (1+3*multiplier) < 20*k
    assert 4**9 == 512**2
    # The superelliptic and the two-coordinate abc targets.
    bound = 1 + 15*upper(15*430**2, 8*(430-5)) + upper(2500)
    assert 46*bound + 150 < 7500*lower(2)
    assert 690 < 430*10
    assert 5226 > 7500*upper(2)
    for t, threshold in ((1, 34), (2, 53), (3, 63), (9, 80)):
        a = 2+F(1, t+1)
        v = 10*upper(3*430**2, 2*(430-5))-F(79, 10)
        value = (F(1, 8)-a/32)*3750*lower(2)-(F(1, 40)+a/2)*v
        assert value-(8*a+1)*upper(2) > threshold
        assert (F(1, 8)-a/32)*5 > (F(1, 40)+a/2)*10/430
    assert (1+7*upper(2))*5 <= 34
    assert (1+7*upper(2))**2 <= 53
    # The centered model selects six hits after skipping the initial one.
    length = F(15*500**2, 8*494)
    span_log = upper(length.numerator, length.denominator)
    assert 14440-4*span_log > 1024*(1+2*span_log-lower(2))
    assert 16*500 > 4+2*1024 and length > 12
    for t, threshold in ((1, 58), (2, 80), (3, 91), (9, 111)):
        a = 2+F(1, t+1)
        v = 10*upper(3*500**2, 2*(500-5))-F(79, 10)
        value = (F(1, 8)-a/32)*3148-(F(1, 40)+a/2)*v
        assert value-(8*a+1)*upper(2) > threshold
        assert (F(1, 8)-a/32)*5 > (F(1, 40)+a/2)*10/500


def height_factor(x):
    return max(abs(x.numerator), x.denominator)


def centered(xs, q):
    a = xs[0]**2
    n = [(x*x-a)//q for x in xs]
    L = max(12, n[-1])

    def derivative(t):
        return sum(prod(t-x for x in row) for row in combinations(n[1:5], 3))

    # On (n[2], n[3]) there is exactly one stationary point, a maximum.
    lo, hi = n[2], n[3]
    while lo < hi:
        mid = (lo+hi)//2
        if derivative(F(2*mid+1, 2)) > 0:
            lo = mid+1
        else:
            hi = mid
    b = [v-lo for v in n]
    m = b[1]*b[4]
    s = [sum(prod(c) for c in combinations(b[1:5], j)) for j in range(5)]
    for r in s+[b[0]+b[5], b[0]*b[5]]:
        assert 2*height_factor(F(r, m)) <= L*L
    t = F(a, q)+lo
    z = F(prod(xs[1:5]), q*xs[0]*xs[5])
    assert prod(t+i for i in b[1:5]) == z**2*(t+b[0])*(t+b[5])
    assert z.denominator*n[-1]**4 >= q*xs[0]*xs[5]


def model(xs, q):
    assert q > 0 and gcd(xs[0], q) == 1
    assert len(set(xs)) == 6 and list(xs) == sorted(xs)
    assert all((x*x-xs[0]**2) % q == 0 for x in xs)
    centered(xs, q)
    b = [(x*x-xs[0]**2)//q for x in xs]
    if sum(b) > 3*b[-1]:
        b = [b[-1]-x for x in reversed(b)]
        q, xs = -q, xs[::-1]
    t = F(xs[0]**2, q)
    y = F(prod(xs), q**3)
    b = b[1:]
    u = b[-1] + F(3, 5)*(b[2]-b[1])
    s, s2, s3, s4, s5 = [sum(prod(c) for c in combinations(b, j))
                          for j in range(1, 6)]
    assert s <= 3*b[-1]
    l = isqrt(s4)
    if s*s+8*l == 4*s2:
        l += 1
    p = t**3 + F(s, 2)*t*t + l*t
    a = F(s*s, 4)+2*l-s2
    b3, c = s*l-s3, l*l-s4
    assert a and abs(4*a) <= 100*u*u
    assert abs(b3) <= F(3, 10)*u**3+3*u
    assert y*y == t*prod(t+e for e in b)
    zs = (y-p, -y-p)
    for z in zs:
        assert z*z+2*p*z+a*t**4+b3*t**3+c*t*t-s5*t == 0
    assert prod(z.denominator for z in zs) * abs(8*a) >= q**4
    assert max(map(height_factor, zs))**2 * 200*u*u >= q**4
    for v in (1, 2, s, 2*l, a, b3, c, -s5):
        h = height_factor(F(v, b[-1]*b[-2]))
        assert h <= max(100*u*u, F(3, 10)*u**3+3*u)


def examples():
    # Test all orientations and exact equations on genuine square terms.
    hits = [i for i in range(1, 28) if gcd(i, 6) == 1]
    for xs in combinations(hits, 6):
        model(xs, 24)
    rng = Random(53)
    for i in range(2000):
        q = rng.randrange(2, 10**(1+i % 27))
        r = rng.randrange(1, q)
        while gcd(r, q) != 1:
            r = rng.randrange(1, q)
        xs = sorted(r+j*q for j in rng.sample(range(1000), 6))
        model(xs, q)
    print(f"Verified the model and both coordinates in {comb(len(hits),6)+2000} examples.")


if __name__ == "__main__":
    polynomials()
    scalar()
    examples()
