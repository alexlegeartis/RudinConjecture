"""Compatible halves and localization for the prefixes in notes/joint-descent.tex.

Use only the Python standard library. The C++ search supplies the positions and
their possible states. All arithmetic on subsets of these positions is redone
here. Every subset of local witnesses gives a valid upper bound.
"""

import argparse
from collections import Counter, defaultdict
from functools import lru_cache, reduce
from itertools import combinations
from math import gcd, isqrt
from multiprocessing import Pool
from operator import xor

if not __debug__:
    raise RuntimeError("The descent calculations require assertions")


def add(basis, x):
    while x:
        i = x.bit_length() - 1
        if i not in basis:
            basis[i] = x
            return True
        x ^= basis[i]
    return False


def kernel(rows, width):
    out = []
    for j in range(width):
        if j in rows:
            continue
        x = 1 << j
        for i in sorted(rows):
            x |= ((x & rows[i]).bit_count() % 2) << i
        assert all((row & x).bit_count() % 2 == 0 for row in rows.values())
        out.append(x)
    return out


def primitive(n):
    v = [x - n[0] for x in n]
    h = gcd(*v)
    return tuple(x // h for x in v), h


@lru_cache(None)
def primes(d):
    assert d > 0
    out = []
    p = 2
    while p*p <= d:
        if d % p == 0:
            out.append(p)
            while d % p == 0:
                d //= p
        p += 1
    if d > 1:
        out.append(d)
    return tuple(out)


@lru_cache(32768)
def local(x, p):
    assert x
    v = 0
    while x % p == 0:
        x //= p
        v ^= 1
    if p == 2:
        return v, (x >> 1) & 1, ((x*x - 1) >> 3) & 1
    return v, int(pow(x, (p-1)//2, p) != 1), 0


def witnesses(n, p):
    """Local points spanning part or all of J(Q_p)/2, as three bit masks."""
    k = len(n)
    full = (1 << k) - 1
    target = (k//2-1) * (3 if p == 2 else 2)
    span, result = {}, []

    def test(t, den=1):
        a, b, c, missing = 0, 0, 0, -1
        for i, j in enumerate(n):
            x = t + den*j
            if x:
                v, u, w = local(x, p)
                a |= v << i
                b |= u << i
                c |= w << i
            else:
                missing = i
        if missing >= 0:
            a |= (a.bit_count() % 2) << missing
            b |= (b.bit_count() % 2) << missing
            c |= (c.bit_count() % 2) << missing
        elif (a.bit_count() | b.bit_count() | c.bit_count()) & 1:
            return False
        r = [m ^ full if m & 1 else m for m in (a, b, c)]
        mask = r[0] + (r[1] << k) + (r[2] << (2*k))
        if add(span, mask):
            result.append((a, b, c))
        return len(result) == target

    for j in n:
        if test(-j):
            return result
    if p == 2:
        for i in range(1, 8, 2):
            for d in (2, 4, 8):
                if test(i, d):
                    return result
    for u in range(1, 16):
        if test(u) or test(-u):
            return result
    step = 1
    while step <= n[-1] * (8 if p == 2 else p):
        for j in n:
            for d in range(1, 9):
                if d % p and test(-j+step*d):
                    return result
        step *= p
    return result


@lru_cache(4096)
def data(n):
    k = len(n)
    full = (1 << k) - 1
    cols = [(-1, (1 << j)-1) for j in range(2, k, 2)]
    spans = {}
    for i, j in combinations(range(k), 2):
        for p in primes(n[j]-n[i]):
            basis = spans.setdefault(p, {k-1: full})
            m = (1 << i) | (1 << j)
            if add(basis, m):
                cols.append((p, m))
    return cols, {p: witnesses(n, p) for p in sorted(set(spans) | {2})}


@lru_cache(16384)
def descent(n):
    """Return rank upper bound, localization nullity and two local tests."""
    k = len(n)
    full = (1 << k)-1
    cols, places = data(n)
    equations = {}
    for p, rows in places.items():
        ch = [local(z, p) for z, _ in cols]
        for a, b, c in rows:
            row = 0
            for i, (_, m) in enumerate(cols):
                r, u, w = ch[i]
                if p == 2:
                    y = a*w ^ b*u ^ c*r
                else:
                    y = a*(u ^ (r & (p % 4 == 3))) ^ b*r
                row |= ((m & y).bit_count() % 2) << i
            add(equations, row)
    selmer = kernel(equations, len(cols))

    def image(r, u, w, mask):
        v = mask ^ (full*(mask & 1))
        return v*(r + (u << k) + (w << (2*k)))

    localized, torsion = {}, {}
    for x in selmer:
        h = 0
        for i, (p, mask) in enumerate(cols):
            if x >> i & 1:
                h ^= image(*local(p, 2), mask)
        add(localized, h)
    for i, ni in enumerate(n):
        h = 0
        for j, nj in enumerate(n):
            if i != j:
                h ^= image(*local(nj-ni, 2), (1 << j) | (1 << i))
        if i == 0:
            branch = h
        else:
            add(torsion, h ^ branch)
    assert len(torsion) <= k-2 <= len(selmer)
    assert all(not add(localized.copy(), x) for x in torsion.values())
    parity = sum((x % 2) << i for i, x in enumerate(n))
    missing = sum(n) % 2 == 0 and add(localized.copy(), image(0, 0, 1, parity))
    return (len(selmer) - (k-2), len(selmer) - len(localized),
            len(torsion) == k-2, missing)


class Joint:
    """One sign bit per larger endpoint and odd prime bits on each gap."""

    def __init__(self, n):
        self.n = n
        k = len(n)
        self.edges = {}
        self.labels = [-1]*(k-1)
        for i, j in combinations(range(k), 2):
            pp = [p for p in primes(n[j]-n[i]) if p != 2]
            start = len(self.labels)
            self.edges[i, j] = [j-1] + list(range(start, start+len(pp)))
            self.labels.extend(pp)
        self.step = 1 << len(self.labels)
        self.equations = {}
        self.unit_bits = [local(x, 2)[1:] for x in self.labels]
        self.groups = {}

    def scope(self, indices):
        """Map each variable to the entries it affects in this Kummer vector."""
        if indices not in self.groups:
            full = (1 << len(indices))-1
            by_variable = defaultdict(list)
            for i, j in combinations(range(len(indices)), 2):
                for v in self.edges[indices[i], indices[j]]:
                    by_variable[v].append((1 << i) | (1 << j))
            self.groups[indices] = [(v, m) for v, masks in by_variable.items()
                                    if (m := reduce(xor, masks)) and m != full]
        return self.groups[indices]

    def constrain(self, indices):
        vals = self.scope(indices)
        parity = [self.n[i] % 2 for i in indices]
        for t in (0, 1):
            for j in range(1, len(indices)):
                z = 0
                for i, m in vals:
                    if ((m >> j) ^ m) & self.unit_bits[i][t]:
                        z ^= 1 << i
                if t and (parity[0] ^ parity[j]) and sum(parity) % 2 == 0:
                    z ^= self.step
                add(self.equations, z)

        n, _ = primitive(tuple(self.n[i] for i in indices))
        for p, rows in data(n)[1].items():
            if p == 2:
                continue
            ch = [(*local(self.labels[i], p)[:2], m, 1 << i) for i, m in vals]
            for a, b, _ in rows:
                if p % 4 == 3:
                    b ^= a
                z = 0
                for u, v, m, bit in ch:
                    if ((a*v ^ b*u) & m).bit_count() % 2:
                        z ^= bit
                add(self.equations, z)

    def odd_step_possible(self):
        return add(self.equations.copy(), self.step)

    def even_step_kernel(self):
        rows = self.equations.copy()
        add(rows, self.step)
        return kernel(rows, len(self.labels)+1)

    def zero(self, indices, vectors):
        """Do all solutions put this entire half in 2J(Q)?"""
        scope = self.scope(indices)
        for j in range(1, len(indices)):
            vals = defaultdict(int)
            for i, m in scope:
                if ((m >> j) ^ m) & 1:
                    vals[self.labels[i]] ^= 1 << i
            for z in vals.values():
                if any((z & x).bit_count() % 2 for x in vectors):
                    return False
        return True

    def known_solution(self, a, q):
        roots = [isqrt(a+q*t) for t in self.n]
        assert all(x*x == a+q*t for t, x in zip(self.n, roots))
        roots = [x if x % 4 == roots[0] % 4 else -x for x in roots]
        result = self.step*(q//8 % 2)
        for (i, j), variables in self.edges.items():
            if roots[j] < 0:
                result |= 1 << (j-1)
            for k in variables[1:]:
                p = self.labels[k]
                value = (roots[i]+roots[j])//2
                r = local(value, p)[0]
                if value % p == 0:
                    r ^= local(q, p)[0]
                if r:
                    result |= 1 << k
        return result

def octuple_rank_test(n):
    counts = sorted(sum(i % 3 == x for i in n) for x in range(3))
    return (sum(n) % 2 == 1 or
            (sum(c % 2 for c in counts) == 2 and max(counts) >= 4))


def check_prefix(item):
    n, states = item
    steps = {t//4 for t in range(16) if states >> t & 1}
    if states >> 16:
        steps = set(range(4))
    assert steps
    zero = second = injective = odd_excluded = False
    joint = Joint(n)
    candidates = []
    for d in (4, 6, 8):
        for indices in combinations(range(len(n)), d):
            u, h = primitive(tuple(n[i] for i in indices))
            rank, nullity, no_four, missing = descent(u)
            zero |= not rank
            second |= d == 8 and rank <= 1 and octuple_rank_test(u)
            injective |= missing and nullity == 0
            odd_excluded |= missing and h % 2 == 1
            if missing and h % 2 and no_four:
                candidates.append(indices)
            if d == 4:
                joint.constrain(indices)
    if zero:
        return "rank zero"
    if second:
        return "octuple rank"
    if injective:
        return "injective"
    if odd_excluded:
        steps -= {1, 3}
    if not steps:
        return "odd step parameter"
    if not joint.odd_step_possible():
        steps -= {1, 3}
    if not steps:
        return "joint odd"
    if steps == {2}:
        vectors = joint.even_step_kernel()
        if any(joint.zero(indices, vectors) for indices in candidates):
            return "joint even"
    return "remain"


def controls():
    tested = 0
    for q in range(24, 2401, 24):
        for a in range(1, 75, 8):
            if gcd(a, q) != 1:
                continue
            hits = [(x*x-a)//q for x in range(1, 201) if (x*x-a) % q == 0]
            if len(hits) < 6:
                continue
            for raw in combinations(hits[:9], min(8, len(hits))):
                # Translate to make the actual first square the new start.
                n = tuple(x-raw[0] for x in raw)
                joint = Joint(n)
                sol = joint.known_solution(a+q*raw[0], q)
                for d in range(4, len(n)+1, 2):
                    for indices in combinations(range(len(n)), d):
                        joint.constrain(indices)
                assert all((z & sol).bit_count() % 2 == 0
                           for z in joint.equations.values())
                assert joint.odd_step_possible() or q % 16 == 0
                tested += 1
    assert tested == 379
    print("Joint equations passed on", tested, "known configurations.")
    sample = (0, 3, 8, 15, 24, 35, 63, 120)
    assert descent(sample) == (2, 0, True, True)
    print("The example of rank two has injective localization and omits the class.")


def prefixes(path, jobs):
    samples = {}
    with open(path, encoding="utf-8") as file:
        for line in file:
            states, *x = map(int, line.split())
            n = tuple(x)
            assert n == tuple(sorted(set(n))) and n[0] == 0
            assert len(n) == 8 and n not in samples and 0 < states < 2**17
            samples[n] = states
    assert len(samples) == 2858
    with Pool(jobs) as pool:
        counts = Counter(pool.imap(check_prefix, samples.items(), chunksize=12))
    print("Prefixes:", counts)
    assert counts["rank zero"] == 1024
    assert counts["octuple rank"] == 32
    assert counts["injective"] == 163
    assert counts["odd step parameter"] == 317
    assert counts["joint odd"] == 3
    assert counts["joint even"] == 69
    assert counts["remain"] == 1250


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prefixes")
    parser.add_argument("--jobs", default=4, type=int)
    args = parser.parse_args()
    controls()
    if args.prefixes:
        prefixes(args.prefixes, args.jobs)
