"""Checks for three-classes.tex, including an exact rank-three certificate."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import factorial, gcd, prod

from check_division_fields import actual, xor
from check_selection import add_vector, exponent
from check_sparse_gaps import legendre, rank
from check_three_gaps import factors

if not __debug__:
    raise RuntimeError("The tests require assertions")


def path():
    for a, b, i, j, k in product((0, 1), repeat=5):
        A, B = (-1)**a, (-1)**b
        z = A**(i+j)*B**(k+j)
        assert not (1+A)*(1+B)*(1-z)
    # Ordered sums of distinct products computed in two ways.
    for positive, negative, zero in product(range(7), repeat=3):
        t = positive + negative
        coeff = [1]
        for x in [1]*positive + [-1]*negative + [0]*zero:
            coeff = [u+x*v for u, v in zip(coeff+[0], [0]+coeff)]
        S = [factorial(i)*c for i, c in enumerate(coeff)]
        for j in range(1, len(S)-1):
            assert S[j+1] == S[1]*S[j]-j*(t-j+1)*S[j-1]
    assert Fraction(2*302, 1300) < Fraction(1, 2)
    for s in range(4, 201):
        a = 2**(s-1)-1
        assert Fraction(27, 4) < a
        assert 2*s*a - (s-1)*(2**s-1) == 2**s-s-1


def split_kernels():
    count = 0
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        chi = [legendre(n, p) for n in range(p)]
        for C in range(1, p):
            def values(t):
                z, y = (t-C*pow(t, -1, p))*(p+1)//2, (t+C*pow(t, -1, p))*(p+1)//2
                assert (y*y-z*z-C) % p == 0
                return z % p, y % p
            table = {t: values(t) for t in range(1, p)}
            assert max(Counter(z*z % p for z, _ in table.values()).values()) <= 4
            for t, (z, y) in table.items():
                changed = minus = 0
                for u, (w, v) in table.items():
                    a = chi[(z+w)*(y+v) % p]
                    b = chi[(z-w)*(y+v) % p]
                    assert (4*(z+w)*(y+v)*(t*u)**2
                            - (t+u)**2*((t*u)**2-C*C)) % p == 0
                    assert (4*(z-w)*(y+v)*(t*u)**2
                            - (t*t-u*u)*(t*u+C)**2) % p == 0
                    changed += a != chi[(u*u-(C*pow(t, -1, p))**2) % p]
                    minus += b != chi[(t*t-u*u) % p]
                    count += 1
                assert max(changed, minus) <= 1
    print(f"Checked both mixed kernels on {count} ordered pairs.")


def count_examples():
    # The Chinese remainder theorem in the proof of the second theorem.
    # Work in the benchmark with primes for which sign * q is square.
    q = 24
    for sign, ps in ((1, [p for p in (7, 11, 19, 23, 31, 43, 47, 59, 67, 71)
                          if legendre(q, p) == 1][:2]),
                     (-1, [p for p in (7, 11, 19, 23, 31, 43, 47, 59, 67, 71)
                           if legendre(q, p) == -1][:2])):
        assert len(ps) == 2
        b = prod(ps)
        counts = Counter(sign*v*v % b for v in range(b))
        hits = [(x*x-1)//q for x in range(1, 1200) if gcd(x, 6*b) == 1]
        target = pow(q, -1, b)
        assert all(counts[(n+target) % b] == 2**len(ps) for n in hits)
        maximum = prod((p+1)//2 for p in ps)
        assert len({n % b for n in hits}) <= maximum
        by_gap = Counter(j-i for i, j in combinations(hits, 2))
        assert (2*sum(v for d, v in by_gap.items() if not d % b) +
                len(hits))*maximum >= len(hits)**2
        W = sum(v*prod(8 for p in ps if d % p == 0) for d, v in by_gap.items())
        divisors = [prod(r) for i in range(len(ps)+1) for r in combinations(ps, i)]
        assert W == sum(7**sum(d % p == 0 for p in ps)
                        * sum(v for j, v in by_gap.items() if j % d == 0)
                        for d in divisors)


def third_basis(g):
    r = 2*g
    pairs = list(combinations(range(r+2), 2))
    labels = {ij: 1 << k for k, ij in enumerate(pairs)}
    labels.update({(j, i): a for (i, j), a in labels.items()})
    rows = [xor(labels[0, k] ^ labels[j, k]
                for k in range(1, r+2) if k != j) for j in range(1, r+2)]
    assert xor(rows) == 0 and rank(rows) == r
    assert rank([w << (j*len(pairs)) for w in rows for j in (0, 1)]) == 2*r


def example():
    # A quartet of starts of a repeated gap in 1+24n.
    n = (10045, 373252, 764337, 4172502)
    d = 5005
    x = (491, 2993, 4283, 10007)
    y = (601, 3013, 4297, 10013)
    B = tuple(j-n[0] for j in n)
    assert B == (0, 363207, 754292, 4162457)
    for shift, z in ((0, x), (d, y)):
        assert all(w*w == 1+24*(j+shift) for j, w in zip(n, z))
        actual(z, B, 24)
    basis = {-1: 1, 2: 2}

    def mask(t):
        return xor(basis.setdefault(p, 1 << len(basis))
                   for p, e in factors(t) if e & 1)

    rows = [1, 2]
    for i, j in combinations(range(4), 2):
        a, b = (x[i]+x[j])//2, (y[i]+y[j])//2
        u, v = a//gcd(a, 6), b//gcd(b, 6)
        gap = B[j]-B[i]
        assert gap % u == gap % v == 0
        # The three columns are the two starting factors, whose product
        # gives the gap, and the half-sum factor of the translated pair.
        rows.extend((mask(u), mask(gap//u), mask(v)))
    assert rank(rows) == len(rows) == 20

    # Independent 2-descent using the Hilbert symbols of the branch points.
    places = {}
    cols = [(-1, {0, 1})]
    for i, j in combinations(range(4), 2):
        for p, _ in factors(B[j]-B[i]):
            space = places.setdefault(p, {})
            add_vector(space, set(range(4)))
            if add_vector(space, {i, j}):
                cols.append((p, {i, j}))
    assert len(cols) == 22
    witnesses = {
        2: [0, 1], 3: [0], 5: [1, 2], 7: [0], 11: [0],
        13: [0, 1], 17: [1], 29: [0], 31: [0], 43: [1],
        53: [2], 61: [0], 67: [0], 79: [0],
    }
    equations = {}
    for p, indices in witnesses.items():
        for i in indices:
            v = [k-B[i] for k in B]
            v[i] = prod(u for u in v if u)
            row = {j for j, (c, subset) in enumerate(cols)
                   if sum(exponent(c, v[k], p) for k in subset) % 2}
            assert add_vector(equations, row)
    assert len(equations) == 17
    assert len(cols)-len(equations)-2 == 3
    print("20 independent square classes and 22 - 17 - 2 = 3 for the rank bound.")


if __name__ == "__main__":
    path()
    split_kernels()
    count_examples()
    for g in range(1, 13):
        third_basis(g)
    example()
