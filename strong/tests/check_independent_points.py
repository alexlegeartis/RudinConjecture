#!/usr/bin/env python3
"""Independent checks for the geometric degree and local height tables."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import isqrt, prod

from check_second_descent import add
from random import Random


if not __debug__:
    raise SystemExit("Run this verifier with assertions enabled.")


def signs():
    # The e-indicators include the signs of the branches themselves.
    rows = Counter()
    opposite = Counter()
    cases = {"infty": (F(1, 4), F(-1, 2), F(-1, 2), F(3, 64)),
             "zero": (F(3, 4), F(-1, 2), F(-1, 2), F(19, 64)),
             "outside": (F(1, 4), F(-1, 4), 0, F(3, 32)),
             1: (F(1, 2), F(-1, 2), 0, F(3, 16)),
             2: (F(1, 4), F(1, 2), 0, F(3, 16)),
             3: (F(1, 2), F(-1, 2), 0, F(3, 16)),
             4: (F(1, 2), F(-1, 2), 0, F(3, 16))}
    for kind, expected in cases.items():
        total = []
        for core in product((-1, 1), repeat=4):
            for x in (-1, 1) if kind == "outside" else (0,):
                if isinstance(kind, int):
                    x = -core[kind-1]
                sigma = (None, *core, x, -x)

                def e(i, j):
                    return int(sigma[i] == sigma[j])

                def diff(i, j):
                    return e(i, j)+e(1, 4)+e(3, 4)-e(i, 4)-e(j, 4)-e(3, 1)

                def u(i):
                    return diff(i, 1)

                l, r = u(2), diff(2, 3)
                assert (l, r) in [(0, 0), (2, 0), (0, 2), (-2, -2)]
                cost = max(0, -u(5)) + (F(1, 2) if kind in (4, "zero") else 0)
                c0, c1 = 0, 0
                if l or r:
                    depth = u(5) if l > 0 else diff(5, 3) if r > 0 else u(5)-l
                    assert depth in ((0, 2) if x else (1,))
                    nxt = 2*min(depth, 2-depth)
                    c0 = -2*depth
                    c1 = -2*nxt
                    if l < 0:
                        c0 += 4*depth-nxt
                        c1 += 4*nxt
                rows[kind] += 1
                total.append((cost, c0, c1))
                if kind != "outside":
                    continue
                i, j = 5, 6
                d = diff(i, j)
                s = min(diff(k, 2)+diff(k, 3)-u(k) for k in (i, j))
                U = u(i)+u(j)+s-2*d
                assert U >= 0
                if l == 2:
                    assert U == 2
                opposite[(tuple(sorted((u(i), u(j)))), d, s, U)] += 1
        h0, a, b = [F(sum(z), len(z)) for z in zip(*total)]
        assert (h0, a, b, (16*h0+4*a+b)/32) == expected

    assert opposite == {((0, 0), 0, 0, 0): 16,
                        ((0, 2), 0, -2, 0): 4,
                        ((-2, 0), -2, -2, 0): 8,
                        ((0, 2), 0, 0, 2): 4}
    # At z_l = 0 the signs of the four other roots determine which
    # of the two sums has a pole.
    assert Counter(map(prod, product((-1, 1), repeat=4))) == {1: 8, -1: 8}
    assert (F(1, 2)*4+F(-4-4+4, 8))*4 == 6
    return sum(rows.values())


def duplicate(lam, x, z):
    return (x*x-lam*z*z)**2, 4*x*z*(x-z)*(x-lam*z)


def valuation(c, p):
    if not c:
        return 10**8
    c = F(c)
    a, b = c.numerator, c.denominator
    e = 0
    while a % p == 0:
        e += 1
        a //= p
    while b % p == 0:
        e -= 1
        b //= p
    return e


def fold(rng):
    count = 0
    for p in (2, 3, 5, 7, 11):
        b = int(p == 2)
        for k in range(13):
            lam = p**k*(p+1)
            if k == 0:
                if p == 2:
                    continue
                lam = 2
            for j in range(-4, 18):
                for unit in (1, -1, 1+p, rng.randrange(1, 100)*p+1):
                    t = F(p)**j*unit
                    x, z = duplicate(lam, t, 1)
                    a, c = valuation(x, p), valuation(z, p)
                    beta = min(k, max(0, j))
                    correction = -min(a, c)+4*min(j, 0)
                    assert -2*beta-2*b <= correction <= -2*beta
                    assert abs(min(k, max(0, a-c))-2*min(beta, k-beta)) <= 2*b
                    count += 1
    return count


def coordinates(rng):
    for _ in range(3000):
        lam = rng.randrange(2, 100)
        t, w = rng.sample(range(-100, 100), 2)
        A, B = duplicate(1-lam, t, w)
        assert duplicate(lam, w-t, w) == (A-B, -B)
        a, b = duplicate(F(1, lam), t, w)
        assert duplicate(lam, lam*t, w) == (lam**4*a, lam**3*b)
        if not t*w:
            continue
        # The product of the two abscissae of P+Q and P-Q, using
        # only g(P)^2 and g(Q)^2, so no radicals are approximated.
        f = lambda u: (u-1)*(1-F(lam, u))
        assert F(t*w, (t-w)**2)**2*(f(t)-f(w))**2 == F(t*w-lam, t-w)**2
        # The two sign flips would have to commute if the product
        # of the edge sums were a square in the geometric field.
        if t != -w:
            assert F(t+w, t-w) == -F(t+w, w-t)


def example():
    # A large parameter on one four-position curve, without any root
    # search. This is a fixed numerical regression for the diagonal.
    indices = [0, 1, 2, 5]
    D = prod(indices[1:])
    point = (24*D, D*prod([1, 5, 7, 11]))
    for _ in range(4):
        point = add(add(point, point, indices), (0, -D), indices)
    a, q = F(D, point[0]).as_integer_ratio()
    assert a.bit_length() == 2547 and q.bit_length() == 2552 and q % 24 == 0
    roots = [isqrt(a+q*i) for i in indices]
    assert all(v*v == a+q*i for i, v in zip(indices, roots))
    errors = []
    for bits in product((-1, 1), repeat=3):
        branches = [x*y for x, y in zip(roots, (1, *bits))]
        r, s, t, u = branches
        c = F(t-u, t-r)
        lam = c*F(s-r, s-u)
        coords = [c, c*F(r, u)]+[c*F(i+r, i+u) for i in branches]
        for x, degree in zip(coords, (F(3, 2), F(19, 2), 6, 6, 6, 6)):
            for _ in range(2):
                U, V = duplicate(lam, x, F(1))
                x = U/V
            bits = max(abs(x.numerator), x.denominator).bit_length()
            errors.append(bits-degree*q.bit_length())
    assert len(errors) == 48 and (min(errors), max(errors)) == (-209, 211)


if __name__ == "__main__":
    random = Random(260231)
    rows = signs()
    depths = fold(random)
    coordinates(random)
    example()
    print(f"Independent points: {rows} sign rows, {depths} local folds, "
          "3000 coordinate and addition checks, 48 height regressions passed.")
