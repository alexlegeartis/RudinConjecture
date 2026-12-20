#!/usr/bin/env python3
"""Check positive-root descent, unit characters and compatibility on six vertices."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import gcd, isqrt, lcm, prod
from random import Random

from check_sparse_gaps import cycles, legendre, rank
from check_three_gaps import factors

if not __debug__:
    raise SystemExit("Run this verifier with assertions enabled.")


def add(P, Q, ns):
    """Cubic chart Y^2 = product(X+D/n), D the product of nonzero n."""
    d = prod(ns[1:])
    a, b, c = [d//n for n in ns[1:]]
    if not P or not Q:
        return P or Q
    x, y = P
    z, w = Q
    if x == z:
        if w == -y:
            return None
        m = F(3*x*x+2*(a+b+c)*x+(a*b+a*c+b*c), 2*y)
    else:
        m = F(y-w, x-z)
    t = m*m-a-b-c-x-z
    v = m*(x-t)-y
    assert (t+a)*(t+b)*(t+c) == v*v
    return t, v


def double(ns, xs, q):
    """Double relative to the positive infinity, mapped to (0,D) on the cubic."""
    d = prod(ns[1:])
    x = xs[0]
    P = (F(d*q, x*x), F(prod(xs)*d, x**4))
    t, y = add(add(P, P, ns), (0, -d), ns)
    a, h = F(d, t).as_integer_ratio()
    ys = [isqrt(a+h*n) for n in ns]
    assert all(v*v == a+h*n for v, n in zip(ys, ns))
    assert F(prod(ys)*d, ys[0]**4) == y
    return ys, h


def descent(ns, xs, q):
    assert q % 16 == 0 and len({t % 8 for t in xs}) == 1
    assert gcd(xs[0], q) == 1
    Q = q//4
    A = {(i, j): (xs[i]+xs[j])//2 for i, j in combinations(range(4), 2)}
    assert all(Q % v == 0 and gcd(v, Q//v) == 1 for v in A.values())
    R = sum(xs)//2
    # The singleton part is the gcd of the three incident half-sums.
    N = [gcd(*(v for ij, v in A.items() if i in ij)) for i in range(4)]
    # Opposite edges in a matching share the other two partition factors.
    common = [gcd(A[0, i], A[tuple(j for j in (1, 2, 3) if j != i)]) for i in (1, 2, 3)]
    O = lcm(*common)
    assert prod(common) == O**2
    P0, rem = divmod(Q, O*prod(N))
    assert not rem and R % O == 0
    q1 = P0*(R//O)
    assert 2*(q1 & -q1) == (q & -q)
    assert all(x*x == N[0]**2+q1*n for x, n in zip(N, ns))
    for i, x in enumerate(N):
        assert F(x*x, q1) == F(prod(v for e, v in A.items() if i in e), Q*R)
    assert N[0]**2*q > xs[0]**2*q1
    return N, q1


def examples():
    total = 0
    for ns, zs in [
            ([0, 11, 50, 65], [21, 23, 29, 31]),
            ([0, 11, 23, 65], [21, 23, 25, 31]),
            ([0, 12, 25, 39], [23, 25, 27, 29]),
            ([0, 12, 25, 105], [23, 25, 27, 37])]:
        assert all(z*z == zs[0]**2+8*n for z, n in zip(zs, ns))
        N, q1 = double(ns, zs, 8)
        x, q = double(ns, N, q1)
        if not total:
            assert q.bit_length() == 259
            assert q1 == 2091181492308048
            assert N == [183061121, 237727513, 371578321, 411628681]
        assert descent(ns, x, q) == (N, q1)
        assert descent(ns, N, q1) == (zs, 8)
        total += 1
    print(f"Recovered both steps and all four roots in each of {total} examples.")


def unit(x, p):
    assert x
    while x % p == 0:
        x //= p
    if p == 2:
        return 1 if x % 4 == 1 else -1
    return legendre(x, p)


def signs():
    rng = Random(933504)
    count = [0]*4
    for q in range(8, 1601, 8):
        D = q//4
        groups = defaultdict(list)
        for t in range(1, 500):
            if gcd(t, q) == 1:
                groups[t*t % q].append((t, t*t//q))
        for hits in groups.values():
            if len(hits) < 6:
                continue
            x, n = zip(*rng.sample(hits, 6))
            for p, e in factors(D):
                pe = p**e
                neg = [(v-x[0]) % (pe*(1+(p == 2))) != 0 for v in x]
                z = [v*(-1)**s for v, s in zip(x, neg)]
                # Eliminate vertex factors by using one reference row.
                def entry(i, j):
                    a, d = (x[i]+x[j])//2, n[j]-n[i]
                    u = a//gcd(a, D)
                    return (unit(u, p)*unit(x[0], p)*unit((-1)**neg[j], p)
                            * unit(d, p)**(neg[i]+neg[j]))

                row = [1]+[entry(0, i) for i in range(1, 6)]
                for i, j in permutations(range(6), 2):
                    assert (z[i]-z[j]) % (pe*(1+(p == 2))) == 0
                    assert entry(i, j) == row[i]*row[j]
                    count[2*(p == 2)+((n[i]-n[j]) % p == 0)] += 1
    assert all(count)
    print(f"Checked {sum(count)} oriented unit characters including {sum(count[1::2])} at gap primes.")


def compatibility():
    # Build every formal cycle equation whose sign bits cancel, using every
    # orientation from smaller to larger endpoint and character -1 on -1.
    def forced(C, B):
        return all(sum((bits[j]+(bits[i]+bits[j])*(ij in B))
                       for ij in C for i, j in [ij]) % 2 == 0
                   for bits in product(range(2), repeat=4))

    E = list(combinations(range(4), 2))
    eq = []
    for C in cycles(range(4)):
        for mask in range(16):
            B = [ij for k, ij in enumerate(C) if mask >> k & 1]
            if forced(C, B):
                eq.append(sum(1 << E.index(ij) for ij in B))
    possible = {e for e in range(64) if all((e & r).bit_count() % 2 == 0 for r in eq)}
    assert possible == {sum(1 << k for k, (i, j) in enumerate(E) if t[i] != t[j])
                        for a, b in product(range(2), repeat=2) for t in [[a, 0, 0, b]]}

    # On a six-set each e_{ij} for a quartet ijkl is t_{ij}(k)+t_{ij}(l).
    S = range(6)
    cols = {(i, j, k): a for a, (i, j, k) in enumerate(
        (i, j, k) for i, j in combinations(S, 2) for k in S if k not in (i, j))}

    def bits(J):
        return [sum(1 << cols[i, j, k] for k in J if k not in (i, j))
                for i, j in combinations(J, 2)]
    rows = []
    for J in combinations(S, 4):
        for r in eq:
            rows.append(sum(v for i, v in enumerate(bits(J)) if r >> i & 1))
    # Every additional equation on a middle edge already follows.
    assert rank(rows) == rank(rows+bits((1, 2, 3, 4)))
    print("Four patterns on one quartet, trivial middle quartet after matching the six-set.")


if __name__ == "__main__":
    examples()
    signs()
    compatibility()
