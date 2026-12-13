"""Exact finite checks for balanced-factors.tex."""

from collections import Counter
from itertools import combinations, permutations
from math import comb, gcd, isqrt, prod
from random import Random

from check_sparse_gaps import legendre
from check_three_gaps import factors
from check_window import PRIMES


if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def sf(x):
    assert x
    return (1 if x > 0 else -1)*prod(p for p, e in factors(abs(x)) if e & 1)


def multiply(a, b):
    cols = list(zip(*b))
    return [[sum(u*v for u, v in zip(row, col)) for col in cols] for row in a]


def fixed_classes(x, q):
    Q = q//4
    n = [(v*v-x[0]*x[0])//q for v in x]
    assert n == sorted(set(n))
    assert all(v*v == x[0]*x[0]+q*j and gcd(v, Q) == 1 for v, j in zip(x, n))
    k = len(n)
    D = [gcd((x[0]+v)//2, Q) for v in x]
    u, v = {}, {}
    for i, j in permutations(range(k), 2):
        a, b = (x[i]+x[j])//2, (x[j]-x[i])//2
        d = gcd(a, Q)
        assert d*gcd(b, Q) == Q and sf(D[i]*D[j]) == sf(d)
        u[i, j], v[i, j] = a//d, b*d//Q
        assert u[i, j]*v[i, j] == n[j]-n[i]
        assert abs(b//gcd(b, Q)) == abs(v[i, j])
    return n, D, u, v


def matrices(x, q, D, u, v):
    k = len(x)
    checks = Counter()
    for p in PRIMES[1:19]:
        if q % p:
            for i, j in u:
                e = legendre(D[i]*D[j], p)
                assert legendre(u[i, j], p) == e*legendre(2*(x[j]+x[i]), p)
                assert legendre(v[i, j], p) == e*legendre(2*q//4*(x[j]-x[i]), p)
                assert (v[i, j] % p == 0) == ((x[i]-x[j]) % p == 0)
                assert (u[i, j] % p == 0) == ((x[i]+x[j]) % p == 0)
                checks["symbols"] += 2
            continue
        residues = Counter(v % p for v in x)
        z, m = residues.most_common(1)[0]
        assert z != 0 and 2*m >= k
        signs = []
        for i in range(k):
            d = D[i]
            while not d % p:
                d //= p
            signs.append(legendre(d, p) if x[i] % p == z else 0)
        B = [[legendre(u.get((i, j), 0), p) for j in range(k)] for i in range(k)]
        rq = sum(signs[i]*signs[j]*B[i][j] for i, j in u)
        assert rq == legendre(z, p)*m*(m-1)

        # The full trace includes all closed walks. Also enumerate simple cycles.
        C = multiply(B, B)
        for length in (4, 6, 8, 10):
            C = multiply(multiply(C, B), B)
            tr = sum(C[i][i] for i in range(k))
            assert tr >= (m-1)**length
            if length == 4 or (length == 6 and k <= 10):
                distinct = sum(prod(B[i][j] for i, j in zip(F, F[1:]+F[:1]))
                               for F in permutations(range(k), length))
                assert abs(tr-distinct) <= comb(length, 2)*k**(length-1)
            checks["traces"] += 1
    return checks


def divisor_estimate(x, n, w, primes, labels):
    # The proof allows replacing J by the maximum number of selected primes
    # actually dividing any nonzero gap. All inequalities here are integral.
    k = len(n)
    Y = max(primes)
    assert min(primes)*2 > Y
    T, R = len(primes), len(labels)
    J = max(sum((n[i]-n[j]) % p == 0 for p in primes) for i, j in w)
    B = max(sum((n[i]-n[j]) % b == 0 for b in labels) for i, j in w)
    assert 2*J <= T
    E = sum(sf(a) in labels for a in w.values())
    rows = [(i, j, b) for i, j in w for b in labels if (n[i]-n[j]) % b == 0]
    chars = {p: [legendre(w[i, j]*b, p) for i, j, b in rows] for p in primes}
    total = sum(sum(c)**2 for c in zip(*chars.values()))
    assert E*(T-J)**2 <= total
    diag = sum(sum(c*c for c in v) for v in chars.values())
    assert diag <= B*k*k*T
    off = collisions = 0
    for p, r in combinations(primes, 2):
        c = sum(a*b for a, b in zip(chars[p], chars[r]))
        off += 2*c
        extra = 0
        for b in labels:
            groups = Counter((n[i] % abs(b), x[i] % (p*r)) for i in range(k))
            extra += sum(h*(h-1) for h in groups.values())
        assert abs(c) <= R*k+isqrt(p*r*(R*k+extra)**2)
        collisions += 2*extra
    assert off+diag == total
    assert collisions <= B*k*k*J*J
    assert E*T*T <= 4*(B*k*k*T+(Y+1)*R*k*T*T+Y*B*k*k*J*J)


def cycle_classes(n, u, rng):
    k = len(n)
    counts = Counter()
    for length in (4, 6, 8):
        for _ in range(120):
            F = rng.sample(range(k), length)
            edges = list(zip(F, F[1:]+F[:1]))
            d = [abs(n[j]-n[i]) for i, j in edges]
            b = sf(prod(u[e] for e in edges))
            for t, e in enumerate(edges):
                m = abs(sf(u[e]))
                missing = m//gcd(m, abs(b))
                assert prod(gcd(d[t], r) for h, r in enumerate(d) if t != h) % missing == 0
                i, j = e
                possible = {j0 for j0 in range(k) if j0 != i and abs(sf(u[i, j0])) == m}
                assert j in possible
                assert all(n[h] % m == n[i] % m for h in possible)
                counts["edges"] += 1
    return counts


def main():
    rng = Random(739)
    checks = Counter()
    for k in (8, 19):
        for q in (8, 24, 72, 80, 120, 168, 240, 504, 840, 2520):
            r = rng.choice([j for j in range(1, q) if gcd(j, q) == 1])
            roots = [j for j in range(1, q*k+1) if (j*j-r*r) % q == 0][:k]
            for signed in (False, True):
                x = [v*rng.choice([-1, 1]) for v in roots] if signed else roots
                n, D, u, v = fixed_classes(x, q)
                checks += matrices(x, q, D, u, v)
                checks += cycle_classes(n, u, rng)
                for w in (u, v):
                    labels = set(rng.sample([sf(w[e]) for e in w], 10))
                    for y in (61, 127):
                        ps = [p for p in PRIMES if y/2 < p <= y and q % p]
                        divisor_estimate(x, n, w, ps, labels)
                        checks["divisor estimates"] += 1
    print("Checked " + ", ".join(f"{n} {name}" for name, n in sorted(checks.items())) + ".")


if __name__ == "__main__":
    main()
