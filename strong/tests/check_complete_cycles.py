#!/usr/bin/env python3
"""Finite checks for the all-cycle argument. No asymptotic tests by sampling."""

from collections import Counter
from itertools import combinations, permutations, product
from math import comb, isqrt, prod

from check_sparse_gaps import legendre
from check_window import PRIMES


if not __debug__:
    raise SystemExit("Run this verifier with assertions enabled.")


def scalar():
    for p in PRIMES:
        if p < 5:
            continue
        g = 1 if p == 5 else 1 + isqrt((p-3)//2)
        assert p*g*g < (p-1)**2
        if p >= 11:
            # 1+sqrt((p-3)/2) < sqrt(p)-1/sqrt(p), before taking floors.
            a = 2*(p-1)**2 + (5-p)*p
            assert a > 0 and a*a > 16*p*(p-1)**2
            assert 2*(p-3) > 9
    for m in range(2, 10001):
        t = {2: 1, 3: 2, 4: 4}.get(
            m, (3*m*m-2*m)//8 if m % 2 == 0 else (3*m*m-4*m+1)//8)
        if m == 2:
            assert 3*(m+1)**2 < 32*t
        else:
            assert 2*(m+1)**2 <= 4*m*m
            assert 3*m*m < 16*t
        if m >= 5:
            assert 3*m*m*22 <= 16*t*15


def finite_field(p, c, signs, chi):
    # Every collection compatible with the off-diagonal factorization
    # is tested on its largest possible diagonal set.
    n = len(signs)
    assert (n-2)**2 <= p
    good = [s for s in signs if chi[2*s] == c]
    g = len(good)
    if g < 2:
        return 0
    assert (g-1)*(n-1) <= (p-3)//2
    d = g-2
    h = (p-1)//2+d
    assert h < p
    w = {s: pow(prod(s-t for t in good if s != t), -1, p) for s in good}
    assert all(sum(w[s]*pow(s, j, p) for s in good) % p == 0 for j in range(d+1))
    f = [comb(h, j)*sum(w[s]*signs[s]*pow(s, h-j, p) for s in good) % p
         for j in range(h+1)]
    assert any(f)
    for t in signs:
        for i in range(d+1):
            assert sum(comb(j, i)*f[j]*pow(t, j-i, p) for j in range(i, h+1)) % p == 0
    return 1


def paley(p):
    chi = [legendre(i, p) for i in range(2*p)]
    counts = [0, 0]
    for c in (-1, 1):
        for first in range(1, p):
            def extend(signs):
                counts[0] += 1
                counts[1] += finite_field(p, c, signs, chi)
                for s in range(max(signs)+1, p):
                    b = chi[first+s]*c
                    if b and all(chi[s+t] == c*b*bt for t, bt in signs.items()):
                        extend({**signs, s: b})

            extend({first: 1})
    return counts


def parity():
    # A product on all four-cycles is equivalent to one bit plus a cut.
    k = 6
    edges = list(combinations(range(k), 2))
    names = {frozenset(e): 1 << j for j, e in enumerate(edges)}

    def cycle(a, b, c, d):
        return sum(names[frozenset(e)] for e in ((a, b), (b, c), (c, d), (d, a)))

    for i, j, h, l, s, t in permutations(range(k)):
        assert cycle(i, j, h, l) == (
            cycle(i, j, s, t) ^ cycle(j, h, t, s) ^
            cycle(h, l, s, t) ^ cycle(l, i, t, s))
    tests = set(cycle(*row) for row in permutations(range(k), 4))
    allowed = {x for x in range(1 << len(edges))
               if all((t & x).bit_count() % 2 == 0 for t in tests)}
    predicted = {sum((c ^ v[i] ^ v[j]) << h for h, (i, j) in enumerate(edges))
                 for c in (0, 1) for v in product((0, 1), repeat=k)}
    assert predicted == allowed and len(allowed) == 1 << k
    for v in product((-1, 1), repeat=k):
        mask = sum((v[j] == -1) << h for h, (i, j) in enumerate(edges))
        assert (mask in allowed) == (len(set(v[1:-1])) == 1)
    return len(allowed)


def local():
    for y in product(range(3, 32, 4), repeat=3):
        assert prod((s+t)//2 for s, t in combinations(y, 2)) % 4 == 3
    for root in range(1, 64, 4):
        for step in (8, 24, 40, 56):
            y = {}
            for v in range(1, 64, 4):
                if (v*v-root*root) % 8 == 0:
                    y[v] = ((v*v-root*root)//8*pow(step//8, -1, 8)) % 8
            pairs = [(r, t) for r, t in combinations(y, 2) if (y[r]-y[t]) % 2]
            for (i, k), (j, l) in product(pairs, repeat=2):
                assert ((i+j)*(k+l)//4-(i+l)*(k+j)//4) % 8 == 4
        for v in range(1, 64, 4):
            if (v*v-root*root) % 32 == 0:
                assert v % 16 == root % 16
    for p in (2, 3):
        classes = Counter()
        base = 8 if p == 2 else p
        for n in range(1, 4097):
            a = n
            while a % p == 0:
                a //= p
            if isqrt(n//a)**2 == n//a:
                classes[n//a, a % base] += 1
        for (power, _), size in classes.items():
            assert size <= 1+4096//(base*power)


if __name__ == "__main__":
    scalar()
    classes = parity()
    local()
    total, polys = map(sum, zip(*(paley(p) for p in PRIMES if 3 <= p <= 31)))
    print(f"Complete cycles: {classes} masks, {total} factorizations, "
          f"{polys} polynomial tests, residue and capacity checks passed.")
