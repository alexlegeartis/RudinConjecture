#!/usr/bin/env python3
"""Check the exact sign identities in notes/prime-profile.tex on CRT samples."""
from collections import Counter
from itertools import permutations, product
from math import gcd, prod


def check(p, power, other, start, counts):
    # Q = q/delta^2. The individual signs at 2 use twice the factor of Q.
    factors = {p: p**power, **other}
    delta = 2 if 2 in other else 1
    Q = prod(factors.values())
    q = delta**2 * Q
    assert gcd(q, start) == 1

    def chi(u):
        z = pow(u, (p-1)//2, p)
        assert z in (1, p-1)
        return 1 if z == 1 else -1

    roots, positions, s, alpha = [], [], [], []
    for bits in product(range(2), repeat=len(factors)):
        pattern = dict(zip(factors, bits))
        x = start
        # Find a root positive and larger than the preceding ones, and
        # avoid the finitely many forbidden residues for the next index.
        for r, f in factors.items():
            m = f * (2 if r == 2 else 1)
            if pattern[r]:
                h = delta*Q//m
                x += (-2*start * pow(h, -1, m) % m) * h
        x %= delta*Q
        if roots and x <= roots[-1]:
            x += ((roots[-1]-x)//(delta*Q)+1) * (delta*Q)
        while True:
            n, remainder = divmod(x*x-start*start, q)
            assert remainder == 0
            if all((n-z) % p for z in positions):
                break
            x += delta*Q
        roots.append(x)
        positions.append(n)
        assert all((x-(-1)**pattern[r]*start) % (f * (2 if r == 2 else 1)) == 0
                   for r, f in factors.items())
        s.append(pattern[p])
        others = prod(f for r, f in other.items() if pattern[r])
        alpha.append(chi(others) * chi(Q//p**power)**s[-1])
    assert roots[0] == start
    u, v = {}, {}
    idx = range(len(roots))
    for i, j in permutations(idx, 2):
        x, y = roots[i], roots[j]
        d = positions[j] - positions[i]
        divisor = prod(f for r, f in factors.items()
                       if (x+y) % (f*(2 if r == 2 else 1)) == 0)
        u[i, j], rem1 = divmod(x+y, delta*divisor)
        v[i, j], rem2 = divmod(y-x, delta*(Q//divisor))
        assert not rem1 and not rem2 and u[i, j]*v[i, j] == d
        rhs = chi(2*start//delta) * chi(-1)**s[j] * alpha[i] * alpha[j]
        assert chi(u[i, j]) == rhs * chi(d)**(s[i]+s[j])
        counts["label"] += 1
    for i, k, j in permutations(idx, 3):
        a = chi(positions[j] - positions[i])
        b = chi(positions[j] - positions[k])
        c = alpha[i] * alpha[k]
        z = c * chi(u[i, j]*u[k, j])
        sigma = (-1)**(s[i]+s[k])
        assert z == a**(s[i]+s[j]) * b**(s[k]+s[j])
        chars = [c * chi(w[i, j]*h[k, j]) for w, h in product((u, v), repeat=2)]
        assert chars == [z, z*b, z*a, z*a*b]
        assert sum(chars) == (1+a)*(1+b)
        assert chars[0]-chars[1]-chars[2]+chars[3] == sigma*(1-a)*(1-b)
        counts["prediction"] += 1
        counts[a, b, s[i], s[k], s[j]] += 1


def main():
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    counts = Counter()
    for p, power, start in product((101, 103), (1, 2, 3), (1, 17)):
        for other in ({3: 3, 5: 25, 7: 7}, {2: 2, 3: 3, 5: 25}, {2: 16, 3: 9, 7: 7}):
            check(p, power, other, start, counts)
    assert len(counts) == 2+4*8
    print(f"Checked {counts['label']} edge labels and {counts['prediction']} sign "
          "predictions, covering all 32 input patterns.")


if __name__ == "__main__":
    main()
