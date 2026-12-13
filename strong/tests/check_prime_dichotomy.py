#!/usr/bin/env python3
"""Signed cycle characters, two-prime matrix moments and the larger sieve."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations
from math import gcd, isqrt, prod
from random import Random

from check_sparse_gaps import legendre
from check_three_gaps import factors
from check_window import PRIMES


if not __debug__:
    raise SystemExit("Run this verifier with assertions enabled.")


def scalar():
    d = F(1, 2000)
    assert (d+2*F(1, 250))*25 < F(22, 100)
    assert 2*F(22, 100) < F(45, 100) < F(1, 2)
    assert 48*d < F(4, 100)
    assert F(1, 2)-2*F(27, 100) == -F(4, 100)
    assert 48*F(1, 2) >= 24
    assert 600*F(1, 10) > 48
    for g in range(1, 101):
        r = 2*g
        theta = F(1, 16*(r*r+2))
        assert theta*(F(4, 3)*r*r+2) < F(1, 12)


def trace(residues, ps):
    # The left hand sum is the trace of the fourth power including repeats.
    m = prod(ps)
    k = len(residues)
    counts = Counter(x % m for x in residues)
    b = [[prod(legendre(x+y, p) for p in ps) for y in residues] for x in residues]
    moment = sum(sum(a*t for a, t in zip(u, v))**2 for u in b for v in b)
    assert moment**2 <= m*k**4*sum(n*n for n in counts.values())**2
    if k <= 6:
        assert moment == sum(b[i][j]*b[j][l]*b[l][h]*b[h][i]
                             for i in range(k) for j in range(k)
                             for l in range(k) for h in range(k))


def sieve(positions, a, q, p):
    b = Counter(n % p for n in positions)
    allowed = [i for i in range(p) if legendre(a+q*i, p) >= 0]
    assert set(b).issubset(allowed)
    k = len(positions)
    collisions = sum(n*(n-1) for n in b.values())
    discrepancy = sum((F(b[i], k)-F(2, p+1))**2 for i in allowed)
    assert F(collisions, k*k) == F(2, p+1)-F(1, k)+discrepancy


def check(q, a, X, n, ps):
    Q = q//4
    powers = [p**e for p, e in factors(Q)]
    u = {}
    labels = range(5)
    for i, j in permutations(labels, 2):
        A = (X[i]+X[j])//2
        D = gcd(A, Q)
        assert D == prod(m for m in powers if (X[i]-X[j]) % (m*(1+(m % 2 == 0))))
        u[i, j] = A//D
        assert (n[j]-n[i]) % u[i, j] == 0
    good = [p for p in ps if q % p]
    for p in good:
        sieve(n, a, q, p)
    for i, j, k, l in permutations(labels, 4):
        edges = [(i, j), (j, k), (k, l), (l, i)]
        U = prod(u[e] for e in edges)
        D = prod(gcd((X[h]+X[t])//2, Q) for h, t in edges)
        assert isqrt(D)**2 == D
        for p in good[:3]:
            assert legendre(U, p) == prod(legendre(X[h]+X[t], p) for h, t in edges)
        for p in ps:
            if q % p == 0 and len({X[h] % p for h in (i, j, k, l)}) == 1:
                assert legendre(U, p) == 1
        if i < j < k < l:
            assert (U > 0) == (X[j]*X[k] > 0)
    tested = 0
    for p, e in factors(Q):
        if p == 2:
            continue
        pe = p**e
        neg = [int((x-X[0]) % pe != 0) for x in X]
        alpha = [legendre(prod(m for m in powers if m != pe
                               and (x-X[0]) % (m*(1+(m % 2 == 0)))), p)
                 *legendre(Q//pe, p)**v for x, v in zip(X, neg)]
        for i, j, k in permutations(labels, 3):
            A, B = legendre(n[j]-n[i], p), legendre(n[j]-n[k], p)
            if not A*B:
                continue
            Z = alpha[i]*alpha[k]*legendre(u[i, j]*u[k, j], p)
            assert Z == A**(neg[i]+neg[j])*B**(neg[k]+neg[j])
            if A == B:
                assert Z == A**(neg[i]+neg[k])
                tested += 1
    return tested


def main():
    scalar()
    rng = Random(1583479)
    ps = PRIMES[1:12]
    moments = predicted = count = 0
    for i in range(500):
        p, pp = rng.sample(ps, 2)
        roots = [rng.randrange(2*p*pp) for _ in range(5 if i < 50 else 15)]
        for primes in ((p,), (p, pp)):
            trace(roots, primes)
            moments += 1
    for q in range(8, 721, 8):
        groups = defaultdict(list)
        for x in range(1, 1100, 2):
            if gcd(q, x) == 1:
                groups[x*x % q].append((x, x*x//q))
        for a, group in list(groups.items())[:10]:
            if len(group) < 5:
                continue
            X, n = zip(*sorted(rng.sample(group, 5)))
            Y = [t*rng.choice((-1, 1)) for t in X]
            predicted += check(q, a, Y, n, ps)
            count += 1
    assert predicted > 1000 and count > 100
    print(f"Checked {moments} matrix moments, {count*120} signed cycles, "
          f"{predicted} sign predictions and {count} progressions.")


if __name__ == "__main__":
    main()
