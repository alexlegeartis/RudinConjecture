#!/usr/bin/env python3
"""Exact tests and a finite version of the four-cycle test of sparse-gaps.tex."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import gcd, prod
from random import Random

from check_three_gaps import factors
from check_window import PRIMES

if not __debug__:
    raise SystemExit("Run this verifier with assertions enabled.")


def legendre(x, p):
    s = pow(x, (p-1)//2, p)
    return -1 if s == p-1 else s


def cycles(vertices):
    for a, b, c, d in combinations(vertices, 4):
        for v in [(a, b, c, d), (a, c, b, d), (a, b, d, c)]:
            yield tuple(tuple(sorted(i)) for i in zip(v, v[1:]+v[:1]))


def oriented():
    assert F(99, 100)**2*20/(61*(F(3, 8)+F(20, 10**5))) > F(82, 100)
    for s in product((0, 1), repeat=4):
        for h in (0, 1):
            # Sorted cycle, with -1 and the middle edge having sign (-1)^h.
            out = sum(h*s[j]+(h if (i, j) == (1, 2) else 0)*(s[i]+s[j])
                      for i, j in [(0, 1), (1, 2), (2, 3), (0, 3)])
            assert out % 2 == 0
    for p in PRIMES[1:26]:
        for shift in range(1, p):
            assert sum(legendre(t*(t+shift), p) for t in range(p)) == -1
            if p % 4 == 1:
                for h in (1, -1):
                    assert 4*sum(legendre(t, p) in (0, h)
                                 and legendre(t+shift, p) in (0, h)
                                 for t in range(p)) <= p+3


def actual():
    rng = Random(13459)
    samples = equal = opposite = 0
    for q in range(24, 2401, 24):
        Q = q//4
        powers = [p**e for p, e in factors(Q)]
        groups = defaultdict(list)
        for t in range(1, 500):
            if gcd(t, q) == 1:
                groups[t*t % q].append((t, t*t//q))
        for hits in groups.values():
            if len(hits) < 6:
                continue
            X, n = zip(*rng.sample(hits, 6))
            for p, e in factors(Q):
                if p == 2:
                    continue
                m = p**e
                neg = [(x-X[0]) % m != 0 for x in X]
                B = [prod(b for b in powers if b != m and
                          (x-X[0]) % (b*(1+(b % 2 == 0)))) for x in X]
                alpha = [legendre(t, p)*legendre(Q//m, p)**s
                         for t, s in zip(B, neg)]
                for i, j in permutations(range(6), 2):
                    a, d = (X[i]+X[j])//2, n[j]-n[i]
                    u = a//gcd(a, Q)
                    assert d % u == 0
                    if neg[i] != neg[j]:
                        assert (d//u) % p != 0
                        if d % p == 0:
                            continue
                        opposite += 1
                    else:
                        equal += 1
                    t = legendre(X[0], p)*legendre(-1, p)**neg[j]*alpha[i]*alpha[j]
                    if neg[i] != neg[j]:
                        t *= legendre(d, p)
                    assert t == legendre(u, p)
                    samples += 1
    assert min(opposite, equal) > 0
    print(f"Checked {samples} edge characters in both orders, {opposite} with opposite signs.")


def rank(rows):
    basis = {}
    for z in rows:
        while z:
            p = z.bit_length()-1
            if p in basis:
                z ^= basis[p]
            else:
                basis[p] = z
                break
    return len(basis)


def cycle_span(indices, primes):
    """Test the two implications in Lemma 1 without knowing the u labels.

    For each relevant cycle, primes giving the required character pattern
    must detect every positive class outside the allowed span. A supplied
    prime must divide Q to carry this implication over to a progression.
    """
    assert len(indices) == 6 and list(indices) == sorted(set(indices))
    d = {(i, j): indices[j]-indices[i] for i, j in combinations(range(6), 2)}
    D = prod(d.values())
    if not all(any(e % 2 and (D//g) % p for p, e in factors(g)) for g in d.values()):
        return False

    def covers(edges, middle=None):
        ps = sorted({p for e in edges for p, _ in factors(d[e])})
        allowed = [sum((k % 2) << ps.index(p) for p, k in factors(d[e]))
                   for e in edges if e != middle]
        rows = []
        for p in primes:
            if p == 2 or any(g % p == 0 for g in ps):
                continue
            h = legendre(-1, p)
            if middle is None and h != 1:
                continue
            if all(legendre(d[e], p) == (h if e == middle else 1) for e in edges):
                rows.append(sum((legendre(g, p) < 0) << j for j, g in enumerate(ps)))
        assert all((u & v).bit_count() % 2 == 0 for u in rows for v in allowed)
        return rank(rows)+rank(allowed) == len(ps)

    for i, j in combinations(range(1, 5), 2):
        if not covers([(0, i), (i, j), (j, 5), (0, 5)], (i, j)):
            return False
    return all(covers(edges) for edges in cycles(range(1, 5)))


def finite():
    sample = [0, 99, 347, 376, 681, 749]
    assert cycle_span(sample, PRIMES)
    assert not cycle_span(sample, PRIMES[:5])
    assert not cycle_span(range(6), PRIMES)
    print("Finite cycle test passed for", sample, "with primes through", PRIMES[-1])


if __name__ == "__main__":
    oriented()
    actual()
    finite()
