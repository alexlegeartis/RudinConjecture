#!/usr/bin/env python3
"""Check rank-points.tex. The finite-place tests use exact rational numbers."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, gcd, isqrt, prod
from random import Random

from check_three_gaps import factors, valuation
from check_window import lower, upper

if not __debug__:
    raise SystemExit("Run this verifier with assertions enabled.")


def scalars():
    alpha = F(27, 392)
    for z in range(52):
        f = F(comb(z, 5)+comb(51-z, 5), comb(51, 5))
        y = 1-F(4*z*(51-z), 51*50)
        assert f <= alpha+(1-alpha)*y
    assert 15990*lower(2) > 11082
    assert F(3, 8)*upper(4)+upper(2)/3+F(1, 6) < 1
    assert (8*upper(2)+upper(4)/3+upper(3, 2))/4 < F(5, 3)
    assert upper(4)/24+upper(16)/48 < F(1, 6)
    assert upper(192)/4 < F(3, 2)
    for k, ell, height, cutoff in [
        (66, F(74, 10), 11082, F(15, 47)),
        (500, F(115, 10), 7218, F(46, 100)),
    ]:
        assert upper(3*k*k, 8) < ell
        assert cutoff/8 > alpha/2
        d = F(height, 8)-F(5, 2)*ell-1
        b = alpha*height/2+3*ell+F(3, 2)
        f = 3*ell/4+F(5, 3)
        assert cutoff*d > b
        assert (cutoff*d-b)**2 > k*f*f/4
    # Lower bound for the derivative of 0.46 d - b - sqrt(K) f / 2 at 500.
    assert cutoff*(1-F(5, k))-4*alpha-F(6, k)-(f+3)/(4*isqrt(k)) > 0
    assert F(54, 100)*(67-6) > 32


def val(x, p):
    if not x:
        return float("inf")
    return valuation(abs(x.numerator), p)-valuation(x.denominator, p)


def phi(u, L):
    if u <= 0:
        return F(0)
    if u >= L:
        return u-F(L, 2)
    return F(u*u, 2*L)


def height(u, L):
    if u == float("inf"):
        return -F(L, 12)
    return F(L, 6)-F(u, 2)+phi(u, L)/2


def bridge(x, y, L):
    return min(x, y)-F(x*y, L) if L else F(0)


def tvalue(t, lam, p):
    L = val(lam, p)
    b = int(p == 2)
    assert L >= 0 and val(1-lam, p) == 0
    u, z, w = [val(t-c, p) for c in (0, 1, lam)]
    beta = min(L, max(0, u))
    r = max(0, -u, u-L, z-w, w-z-L)
    avg = F(L, 24)-bridge(beta, beta, L)/4+F(r, 8)
    translates = (t, lam/t, (t-lam)/(t-1), lam*(t-1)/(t-lam))
    assert avg == sum(height(val(x, p), L) for x in translates)/4
    coeff = F(u+z+w, 2)
    dbl = (t*t-lam)**2/(4*t*(t-1)*(t-lam))
    residual = height(val(dbl, p), L)-4*height(u, L)-coeff+F(L, 2)-b
    assert -b <= residual <= 0
    return avg, (u, beta, z+w-u, (t-1)*(t-lam)/t)


def pair(P, S, vdiff, depth, L, b, p):
    x, j, s, g = P
    y, k, t, h = S
    U = x+y+min(s, t)-2*vdiff
    G = 2*height(x, L)+2*height(y, L)+vdiff-F(L, 3)
    R = 2*height(U, L)-G
    assert R == depth+bridge(j, k, L), (P, S, vdiff, depth, L, R)
    # Recover the two valuations after addition from the sum and
    # product of the two squared expressions, in either order.
    lo = min(val(2*(g+h), p), val(g-h, p))
    hi = 2*val(g-h, p)-lo
    r, z = [height(x+y+d-2*vdiff, L) for d in (lo, hi)]
    assert U <= x+y+lo-2*vdiff <= U+2*b
    # Here r and z already have the b/3 approximation of Lemma 1.
    assert -F(4*b, 3) <= r+z-G <= F(2*b, 3)
    assert R-3*b <= r-z <= R+F(5*b, 3)


def chart(B, p):
    for a, b, c, d in permutations(B):
        def trans(x):
            return F((x-a)*(c-d), (x-d)*(c-a))
        lam = trans(b)
        if val(lam, p) >= 0 and val(1-lam, p) == 0:
            return trans, lam
    raise AssertionError("no chart")


def finite(X, n, Q, p):
    B = [-x for x in X[:4]]
    e, b = val(Q, p), int(p == 2)
    signs = [1]*6
    if e:
        for i in range(6):
            if (X[0]-X[i]) % p**(e+b):
                signs[i] = -1
                assert (X[0]+X[i]) % p**(e+b) == 0
    A = [val(a-c, p) for a, c in combinations(n[:4], 2)]
    trans, lam = chart(B, p)
    L = val(lam, p)
    data = []
    I = [len(set(signs[:4]+[s])) == 1 for s in signs[4:]]
    for i in (4, 5):
        avg, row = tvalue(trans(X[i]), lam, p)
        data.append(row)
        s = sum(signs[:4])
        term = F(1, 8)+F(s*s-4, 96)+F(signs[i]*s, 16)
        Ai = max(val(n[i]-z, p) for z in n[:4])
        assert abs(avg+F(e*I[i-4], 2)-e*term) <= F(max(A), 4)+F(Ai, 8)
        beta = row[1]
        assert bridge(beta, beta, L) <= max(A)
    x, y = X[4:]
    depth = max(0, min(val(F((x-y)*(a-c), (x-a)*(y-c)), p)
                       for a, c in permutations(B, 2)))
    assert 0 <= depth-2*e*all(I) <= val(n[4]-n[5], p)+min(A)
    pair(*data, val(trans(x)-trans(y), p), depth, L, b, p)
    if e and all(I):
        assert val(data[0][-1]/data[1][-1]-1, p) >= 2*e
    return (min(signs[:4].count(1), signs[:4].count(-1)), all(I)) if e else None


def real(X, n, Q):
    a, d, h, k = sorted(-x for x in X[:4])
    c = F(k-h, h-a)
    x, y = X[4:]
    transform = lambda u: 1+c*F(u-a, u-k)
    lam, t, u = map(transform, (d, x, y))
    M = max(n)
    assert 0 < lam < 1 and min(t, u) > 1
    assert 4*M**3*min(lam, 1-lam) >= 1
    assert abs(t/(t-u)) == abs(F((x-h)*(y-k), (x-y)*(h-k)))
    size = 1+F(X[0]**2-4*Q*n[0], 4*Q)
    assert 4*max(t, u)/abs(t-u) <= 64*M**2*size**2
    # Squared duplication identity of Section 3, using both ordinates
    # through the symmetric functions in the two addition abscissae.
    f = lambda z: z*(z-1)*(z-lam)
    dbl = lambda z: (z*z-lam)**2/(4*f(z))
    m = (f(t)+f(u))/(t-u)**2+1+lam-t-u
    e = 4*f(t)*f(u)/(t-u)**4
    value = prod((m-b)**2-e for b in (0, 1, lam))
    assert (dbl(t)-dbl(u))**2 == (t-u)**8*value/(16*(f(t)*f(u))**2)
    assert m >= 1 and (m-1)**2 >= e


def actual():
    rng = Random(5281)
    pool = []
    for q in range(24, 2401, 24):
        groups = defaultdict(list)
        for x in range(5, 700):
            if gcd(x, q) == 1 and x*x >= q:
                groups[x*x % q].append((x, x*x//q))
        pool.extend((q, h) for h in groups.values() if len(h) >= 6)
    total, types = 0, set()
    for _ in range(500):
        q, hits = rng.choice(pool)
        Q = q//4
        X, n = map(list, zip(*rng.sample(hits, 6)))
        real(X, n, Q)
        primes = {p for x in [Q]+[abs(a-c) for a, c in combinations(n, 2)]
                  for p, _ in factors(x)}
        for p in primes:
            types.add(finite(X, n, Q, p))
            total += 1
        # Rational square class of the twist for two additional points.
        def twist(y):
            return prod((x+y)//2 for x in X[:4])

        def small(y):
            return prod((x+y)//2//gcd(Q, (x+y)//2) for x in X[:4])

        h = prod(twist(x)*small(x) for x in X[4:])
        assert isqrt(h)**2 == h
    assert {None, (0, True), (0, False), (1, False), (2, False)} == types
    print(f"Checked {total} local charts from 500 choices of six actual roots.")


def arbitrary():
    # Build rational Legendre parameters and abscissae, including
    # points near each of the branches and in the annulus at bad reduction.
    rng = Random(1138)
    count = 0
    for p, L in product((2, 3, 5, 7), range(9)):
        if not L and p == 2:
            continue
        lam = F((p+1)*p**L if L else p+2)
        branches = (F(0), F(1), lam)
        vals = sorted({t+F(a)*F(p)**u for t in branches
                       for u in range(-4, 14) for a in range(1, 5)}
                      - set(branches))
        rows = {x: tvalue(x, lam, p)[1] for x in vals}
        for _ in range(160):
            x, y = rng.sample(vals, 2)
            dist = val(x-y, p)
            depth = max(0, dist-max(
                [val(x-a, p)+val(y-c, p)-val(a-c, p)
                 for a, c in permutations(branches, 2)]
                + [val(t-a, p) for t in [x, y] for a in branches]))
            pair(rows[x], rows[y], dist, depth, L, p == 2, p)
            count += 1
    print(f"Checked {count} further local pairs, including wild reduction.")


if __name__ == "__main__":
    scalars()
    actual()
    arbitrary()
