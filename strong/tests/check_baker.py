#!/usr/bin/env python3
"""Check the two quartic systems and the estimates in rational-baker.tex."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt, prod

from check_three_gaps import factors, split
from check_window import PRIMES, lower, upper

if not __debug__:
    raise SystemExit("Run this verifier with assertions enabled.")


def rad(n):
    return prod(p for p, _ in factors(n))


def moments():
    for t, bound in ((13, 2), (64, 6)):
        assert sum(1-lower(p)/upper(t) for p in PRIMES if p <= t) < bound
    slope = F(3, 32)-F(3, 8*13)*upper(12)
    cost = 9+12*upper(12)/lower(13)
    assert 7218*slope > 159
    assert cost*upper(500)+12*upper(12)+upper(6, 5) < 159
    assert 8*slope > cost/500
    assert 6*upper(4)+upper(6, 5) < 9
    # Lower and upper bounds on h' for a fourth-power coefficient ratio.
    m = upper(3*500**2, 8)
    lhs = F(1, 10)*(1-F(4, 52))*7218-F(53, 5)*upper(500)-F(9, 8)*upper(2)
    rhs = F(24, 5)*(F(19, 12)*(6*m+F(3, 2)*upper(2))+9)
    assert lhs > 599 and rhs < 574
    assert F(8, 10)*(1-F(4, 52)) > (F(53, 5)+F(24, 5)*19)/500


MATCH = [(), ((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
EDGES = list(combinations(range(4), 2))


def relations(P, a, b):
    yield [b[1], b[3], b[2]], [P[1], P[3], P[2]]
    for i, j in combinations([1, 2, 3], 2):
        k = 6-i-j
        yield [a[i], b[k], a[j]], [P[j], P[0], P[i]]


def check_relation(C, xyz):
    A, B, D = [c*x**4 for c, x in zip(C, xyz)]
    assert A + B == D
    G = gcd(A, B)
    assert prod(C) % G**2 == 0
    assert prod(C)*prod(xyz) % (G**2*rad((A//G)*(B//G)*(D//G))) == 0
    found = False
    for i in [0, 1]:
        g = gcd(C[i], C[2])
        u, v = [isqrt(isqrt(c//g)) for c in (C[i], C[2])]
        if C[i] != g*u**4 or C[2] != g*v**4:
            continue
        found = True
        c, y = C[1-i], xyz[1-i]
        G0 = gcd(u*xyz[i], v*xyz[2])
        assert u*v % G0 == 0
        L, S = v*xyz[2]//G0, u*xyz[i]//G0
        assert L > S > 0 and g*G0**4*(L**4-S**4) == c*y**4
        e, f, h = (L-S)**2, (L+S)**2, 2*(L**2+S**2)
        H = gcd(e, f)
        assert e+f == h and H in [1, 4]
        assert 2*(h//H) >= L**2
        assert rad((e//H)*(f//H)*(h//H)) <= 2*rad(g*c)*L
    return found


def system(X, Y, gamma, Q, reference):
    assert len(X) == len(Y) == 4 and gcd(Q, prod(X)*prod(Y)*reference) == 1
    P, N = [1]*4, [1]*4
    D = {e: 1 for e in EDGES}
    for p, e in factors(Q):
        m = p**e*(2 if p == 2 else 1)
        s = [1 if (x-reference*y) % m == 0 else -1 for x, y in zip(X, Y)]
        assert all((x-sign*reference*y) % m == 0 for x, y, sign in zip(X, Y, s))
        for i, j in EDGES:
            if s[i] != s[j]:
                D[i, j] *= p**e
        T = P
        if prod(s) < 0:
            s[0] *= -1
            T = N
        t = [i for i in range(1, 4) if s[i] == s[0]]
        assert len(t) in [1, 3]
        T[t[0] if len(t) == 1 else 0] *= p**e
    assert prod(P)*prod(N) == Q
    alpha, beta = {}, {}
    for i, j in EDGES:
        L, S = X[i]*Y[j], X[j]*Y[i]
        A, B = (L+S)//2, (L-S)//2
        d = D[i, j]
        assert A > B > 0 and A*B == gamma[i, j]*Q**2
        assert A % d**2 == 0 and B % (Q//d)**2 == 0
        alpha[i, j], beta[i, j] = A//d**2, B//(Q//d)**2
    count = 0
    for T, switch in ((P, False), (N, True)):
        a, b = [1]*4, [1]*4
        for i, edges in enumerate(MATCH[1:], 1):
            for e in edges:
                f, g = alpha[e], beta[e]
                if switch and e[0] == 0:
                    f, g = g, f
                a[i] *= f
                b[i] *= g
        all_c = all_xyz = 1
        for c, xyz in relations(T, a, b):
            count += check_relation(c, xyz)
            all_c *= prod(c)
            all_xyz *= prod(xyz)
            assert prod(T)**4 <= 2*max(*a, *b)*max(xyz)**16
        assert all_c == prod(gamma.values())**2
        assert all_xyz == prod(T)**3
    return count, alpha


def examples():
    total = [0, 0]
    with_ratio = [0, 0]
    overlaps = 0
    for q in range(24, 2401, 24):
        Q = q//4
        residues = defaultdict(list)
        for x in range(1, 400):
            if gcd(x, q) == 1:
                residues[x*x % q].append((x*x//q, x))
        for a, hits in residues.items():
            gaps, sums = defaultdict(list), defaultdict(list)
            for (s, x), (t, y) in combinations(hits, 2):
                gaps[t-s].append((s, x, y))
                sums[s+t].append((t-s, x*y))
            for d, pairs in gaps.items():
                for four in combinations(pairs[:5], 4):
                    r, Y, X = zip(*four)
                    gamma = {(i, j): 4*d*(r[j]-r[i]) for i, j in EDGES}
                    n, alpha = system(X, Y, gamma, Q, 1)
                    total[0] += 1
                    with_ratio[0] += n > 0
                    overlaps += len(set(Y + X)) < 8
                    # Recover the three-gap coefficients using a different split.
                    u = [(y+x)//2 for x, y in zip(Y[:3], X[:3])]
                    v = [(y-x)//2 for x, y in zip(Y[:3], X[:3])]
                    A, B, g = split(u, v)
                    z = [a0*b0 for a0, b0 in zip(A, B)]
                    for i, j in combinations(range(3), 2):
                        k = 4-i-j
                        m = d*F((A[0]*B[k])**2-(A[k]*B[0])**2, z[i+1]*z[j+1])
                        assert g**2*(z[i+1]*z[j+1])**2*m/d == u[i]*u[j]-v[i]*v[j]
                        t = int(m)*d*alpha[i, j]
                        assert isqrt(t)**2 == t
            for s, pairs in sums.items():
                for three in combinations(sorted(pairs)[:5], 3):
                    delta, X = zip((0, a+2*Q*s), *three)
                    gamma = {(i, j): delta[j]**2-delta[i]**2 for i, j in EDGES}
                    n, alpha = system(X, [1]*4, gamma, Q, a)
                    total[1] += 1
                    with_ratio[1] += n > 0
                    assert all(isqrt(alpha[0, i])**2 == alpha[0, i] for i in (1, 2, 3))
    assert overlaps > 0
    assert all(0 < k < n for k, n in zip(with_ratio, total))
    print("Gap and sum configurations:", total, "with fourth-power ratio:", with_ratio,
          "gap overlaps:", overlaps)


if __name__ == "__main__":
    moments()
    examples()
