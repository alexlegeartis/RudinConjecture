#!/usr/bin/env python3
"""Check the congruence counts underlying typical-pairs.tex with exact integers."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, prod
from random import Random

from check_sparse_gaps import legendre


if not __debug__:
    raise SystemExit("Run this verifier with assertions enabled.")


def discrepancy(B, p):
    b = Counter(x % p for x in B)
    v = F(2, p+1)
    assert len(b) <= (p+1)//2
    delta = F(sum(m*m for m in b.values()), len(B)**2)-v
    assert delta == (sum((F(m, len(B))-v)**2 for m in b.values())
                     + ((p+1)//2-len(b))*v*v)
    return delta


def test(a, q, N, r, s, primes):
    n = len(N)
    hits = {(x, y): (r+s)*a + q*(r*x+s*y) for x in N for y in N}
    good = {}
    checks = Counter()
    for p in primes:
        if q*r*s % p == 0:
            continue
        residues = {i for i in range(p) if legendre(a+q*i, p) >= 0}
        assert len(residues) == (p+1)//2
        phi = {b: (-r*q*b-(r+s)*a)*pow(s*q, -1, p) % p for b in residues}
        events = {key for key, t in hits.items() if t % p == 0}
        delta = discrepancy(N, p)
        v = F(2, p+1)
        if legendre(-r*s, p) < 0:
            b = -a*pow(q, -1, p) % p
            assert set(phi.values()) & residues == {b}
            assert events == {(x, y) for x in N for y in N if x % p == y % p == b}
            assert F(len(events), n*n) <= 2*(delta+v*v)
            checks["inert"] += 1
        else:
            assert set(phi.values()) == residues
            assert abs(F(len(events), n*n)-v) <= delta
            blocks = defaultdict(list)
            for x in N:
                blocks[x % p].append(x)
            good[p] = (events, [(B, blocks.get(phi[b], ())) for b, B in blocks.items()])
            checks["split"] += 1
    for p, l in combinations(good, 2):
        events, rectangles = good[p]
        matches = good[l][0]
        v = F(2, l+1)
        conditional = F(0)
        count = 0
        pairs = 0
        for B, C in rectangles:
            if not C:
                continue
            assert set(product(B, C)) <= events
            pairs += len(B)*len(C)
            summand = len(set(product(B, C)) & matches)
            count += summand
            error = abs(F(summand, len(B)*len(C))-v)
            bound = (discrepancy(B, l)+discrepancy(C, l))/2
            assert error <= bound
            conditional += len(B)*len(C)*bound
        assert pairs == len(events) and count == len(events & matches)
        assert abs(count-len(events)*v) <= conditional
        checks["conditional"] += 1
    for m in (1, 2, 3):
        targets = {v for v in hits.values() if
                   sum(v % p == 0 for p in good) >= m}
        divisors = [prod(c) for i in range(m+1) for c in combinations(good, i)]
        assert all(sum(t % d == 0 for d in divisors) >= 2**m for t in targets)
        for d in divisors:
            b = -(r+s)*a*pow(q, -1, d) % d
            assert all((v % d == 0) == ((r*x+s*y) % d == b) for (x, y), v in hits.items())
        checks["products"] += len(divisors)
    return checks


def modulus(a, q, N, primes):
    P = [p for p in primes if q % p]
    n = len(N)
    assert max(N)-min(N) <= n*n
    checks = 0
    for h in range(1, 4):
        for ps in combinations(P, h):
            m = prod(ps)
            u = prod((p+1)//2 for p in ps)
            assert all(legendre(q*x+a, p) >= 0 for x in N for p in ps)
            assert len({x % m for x in N}) <= u
            C = Counter(x-y for x in N for y in N if x > y and (x-y) % m == 0)
            assert 2*sum(C.values()) >= F(n*n, u)-n
            assert 2*max(C.values(), default=0) >= F(m, u)-F(m, n)
            checks += 1
    return checks


def main():
    prs = (3, 5, 7, 11, 13, 17, 19, 23)
    rnd = Random(260131)
    counts = Counter()
    for q in (8, 24, 40, 48, 120, 168):
        for a in range(1, q, 2):
            if gcd(q, a) != 1:
                continue
            N = [(v*v-a)//q for v in range(1, 720, 2) if v*v % q == a]
            if len(N) < 20:
                continue
            if max(N)-min(N) <= len(N)**2:
                counts["modulus"] += modulus(a, q, N[:80], prs)
            T = rnd.sample(N, 15)
            for r, s in ((1, -1), (1, 1), (1, -4), (2, 3), (-7, 2)):
                counts.update(test(a, q, T, r, s, prs))
    assert min(counts.values()) > 0 and len(counts) == 5
    print("Pair counts and conditional discrepancies passed", dict(counts))


if __name__ == "__main__":
    main()
