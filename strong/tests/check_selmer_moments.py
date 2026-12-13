"""Finite controls for the descent, model and sieve in selmer-moments.tex."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import prod
from random import Random

from check_selection import exponent
from check_sparse_gaps import legendre
from check_window import PRIMES


if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def local_rows(rng):
    # Compare every matrix entry to the product Hilbert symbol. Use both
    # possible branch points, with the positions in an arbitrary order.
    seen = Counter()
    for s in (4, 6, 8):
        edges = list(combinations(range(s), 2))
        for _ in range(32):
            n = rng.sample(range(8000), s)
            labels = {}
            for p in PRIMES[1:48]:
                pairs = [(i, j) for i, j in edges if (n[i]-n[j]) % p == 0]
                if len(pairs) == 1:
                    i, j = pairs[0]
                    if (n[i]-n[j]) % (p*p):
                        labels[p] = pairs[0]
            for p, e in labels.items():
                for i in e:
                    b = [v-n[i] for v in n]
                    b[i] = prod(x for x in b if x)
                    for q, f in labels.items():
                        symbol = (-1)**sum(exponent(q, b[j], p) for j in f)
                        meet = len(set(e) & set(f))
                        seen["diagonal" if p == q else meet] += 1
                        if p == q:
                            want = prod(legendre(n[j]-n[i], p)
                                        for j in range(s) if j not in e)
                        else:
                            want = legendre(q, p) if meet == 1 else 1
                        assert symbol == want
    assert set(seen) == {0, 1, 2, "diagonal"}
    return sum(seen.values())


def span(rows):
    out = {0}
    for v in rows:
        out |= {w ^ v for w in out}
    return frozenset(out)


def model(s, k, rng):
    # Every subspace assignment for (4, 2), then a perfect matching
    # attaining equality and reproducible samples in the (6, 3) case.
    edges = [frozenset(e) for e in combinations(range(s), 2)]
    near = [[j for j, f in enumerate(edges) if len(e & f) == 1] for e in edges]
    spaces = sorted({span(rows) for rows in product(range(2**k), repeat=k)},
                    key=lambda u: (len(u), sorted(u)))
    assert len(spaces) == {2: 5, 3: 16}[k]
    if s == 4:
        cases = product(spaces, repeat=len(edges))
    else:
        matching = [spaces[-1] if min(e) % 2 == 0 and max(e) == min(e)+1
                    else spaces[0] for e in edges]
        cases = [matching] + [rng.choices(spaces, k=len(edges)) for _ in range(400)]
    count = 0
    for U in cases:
        count += 1
        W = [span(set().union(*(U[j] for j in adj))) for adj in near]
        for h in range(1, k+1):
            surplus = sum(len(u) >= 2**h > len(w) for u, w in zip(U, W))
            deficit = sum(len(w) >= 2**h > len(u) for u, w in zip(U, W))
            assert deficit >= (s-2)*surplus
        # For a row v, the fresh bits give a uniform element of W + <v>.
        # Compute the reciprocal of its size, scaled by 2**k.
        total = 0
        for u, w in zip(U, W):
            row_sum = sum(2**k // len(w | {x ^ v for x in w}) for v in u)
            assert 2*len(w)*row_sum == 2**k*(len(u) + len(u & w))
            total += row_sum
        assert total <= 2**k*len(edges)
        if s == 6 and count == 1:
            assert total == 2**k*len(edges)
    return count


def collision_fourier():
    # Compute p^s times each coefficient in two ways. The collision set
    # is stable under scaling, so all nonzero dot products occur equally
    # often and the character sum is an integer.
    p, s = 5, 4
    tuples = list(product(range(p), repeat=s))
    collisions = [x for x in tuples if len(set(x)) < s]
    edges = list(combinations(range(s), 2))
    expansion = Counter()
    for mask in range(1, 2**len(edges)):
        blocks = [{i} for i in range(s)]
        for t, (i, j) in enumerate(edges):
            if (mask >> t) & 1:
                a = next(c for c in blocks if i in c)
                b = next(c for c in blocks if j in c)
                if a != b:
                    blocks.remove(b)
                    a.update(b)
        key = tuple(sorted(tuple(sorted(c)) for c in blocks))
        expansion[key] += (-1)**(mask.bit_count()-1)
    for freq in tuples:
        counts = Counter(sum(a*b for a, b in zip(freq, x)) % p for x in collisions)
        assert all(counts[j] == counts[1] for j in range(1, p))
        raw = counts[0]-counts[1]
        grouped = sum(sign*p**len(blocks) for blocks, sign in expansion.items()
                      if all(sum(freq[i] for i in block) % p == 0 for block in blocks))
        assert raw == grouped
        if sum(bool(a) for a in freq) == 1:
            assert raw == 0
    return len(tuples)


def normalization():
    # Enumerate assignments including unused primes. Only those unused
    # primes appear in the sieve normalizer.
    primes, r = (7, 11, 13), 6
    mass = second = 0
    for labels in product(range(r+1), repeat=len(primes)):
        probability = gamma = sieve = Fraction(1)
        for p, label in zip(primes, labels):
            probability *= Fraction(1 if label else p, p+r)
            if label:
                gamma *= Fraction(p+r, p)
                sieve /= p
            else:
                sieve *= Fraction(p, p+r)
        assert probability*gamma == sieve
        mass += probability
        second += probability*gamma**2
    assert mass == 1
    assert second == prod(1 + Fraction(r, p+r)*(Fraction(p+r, p)**2-1)
                          for p in primes)


if __name__ == "__main__":
    rng = Random(8291)
    entries = local_rows(rng)
    assignments = model(4, 2, rng) + model(6, 3, rng)
    coefficients = collision_fourier()
    normalization()
    print(f"Checked {entries} Hilbert entries, {assignments} subspace assignments, "
          f"{coefficients} collision coefficients and the sieve normalization.")
