"""Exact finite checks for notes/affine-copies.tex, using only the standard library."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import factorial, gcd, lcm, prod
from random import Random

if not __debug__:
    raise RuntimeError("The checks require Python assertions")


def arithmetic():
    # The bounds for larger s follow by differentiation or the quadratic in the text.
    R = 10**5
    assert 2001**3 < R**2
    assert 620 * Q(1152, 100) < 7218
    # exp(11.52) > R
    assert sum(Q(1152, 100)**i / factorial(i) for i in range(50)) > R
    assert Q(278, 100) / Q(62, 10) < Q(45, 100)
    assert 1 - Q(11, 620) > Q(98, 100)
    assert Q(1225, 1000) + Q(10, 62) < Q(14, 10)
    for s in range(10, 151):
        m = 2*s+1
        n = (m-4)*(s+1)
        assert n+2 == m*(s-1)
        b = Q(27, 10)*s*s-2*s+2
        assert 2*b-Q(8, 3)*n == Q((s-10)**2, 15) + Q(16, 3)
        assert 2*(s+2) < R
        assert (1000*(n+2))**100 <= R**(8*s*s-600)
        assert factorial(s+2)**10 <= R**(s*s)
        assert Q(556, 100)*s*s+7*s-2*m+Q(s*s, 10) < 6*s*s
    assert 16+104+48+64+169+64+192 <= 1000


def coeffs(B):
    x, y, z = B[1:]
    return x+y+z, x*y+x*z+y*z, x*y*z


def phi(B, copies, T, Z):
    e, b, c = coeffs(B)
    (r, d), (w, v) = copies
    u, t = T+r, T+w
    return ((v*u-d*t)**2*Z**2
            - 2*((v*u+d*t)*(c*d*v+e*u*t)+2*b*d*v*u*t+2*u*u*t*t)*Z
            + (c*d*v-e*u*t)**2 - 4*(c*(v*u+d*t)*u*t+b*u*u*t*t))


def check_duplicate(B, v, w):
    L = B[-1]
    c = prod(B[1:])
    a, b, d = [-c//x for x in B[1:]]
    roots = (0, b-a, d-a)
    _, A, D = roots
    F = (v*v-A*D*w*w)**2
    G = 4*w*prod(v-t*w for t in roots)
    for t in roots:
        c_t = prod(t-z for z in roots if z != t)
        assert F-t*G == ((v-t*w)**2-c_t*w*w)**2
    assert 4*(A*D*(A-D))**2 % gcd(F, G) == 0
    mx = max(abs(v), abs(w))
    assert 64*L**10*max(abs(F), abs(G)) >= mx**4
    assert max(abs(F), abs(G)) <= 16*L**4*mx**4


def add(B, c1, c2, T, roots):
    e, b, c = coeffs(B)

    def coordinates(h):
        r, d = h
        x = c*d/(T+r)
        y = Q(c*prod(roots[r+d*t] for t in B), roots[r]**4)
        assert y*y == x**3+b*x*x+e*c*x+c*c
        check_duplicate(B, (x+c//B[1]).numerator, (x+c//B[1]).denominator)
        return x, y

    x, y = coordinates(c1)
    w, z = coordinates(c2)
    if x == w:
        return 0
    for sign in (-1, 1):
        a = ((y+sign*z)/(x-w))**2-b-x-w
        assert phi(B, (c1, c2), T, a) == 0
    return 1


def examples():
    # The small benchmark produces both repetitions with coincident points
    # and repetitions with distinct points.
    roots = {(x*x-1)//24: x for x in range(1, 100) if gcd(x, 6) == 1}
    B = (0, 1, 2, 5)
    assert not add(B, (0, 1), (1, 25), Q(1, 24), roots)
    groups = defaultdict(list)
    for n in combinations(sorted(roots), 4):
        h = gcd(*(i-n[0] for i in n[1:]))
        left = tuple((i-n[0])//h for i in n)
        right = tuple((n[-1]-i)//h for i in reversed(n))
        if left <= right:
            groups[left].append((n[0], h))
        else:
            groups[right].append((n[-1], -h))
    count, overlaps, reflections = 0, 0, 0
    for B, copies in groups.items():
        for c1, c2 in combinations(copies, 2):
            new = add(B, c1, c2, Q(1, 24), roots)
            count += new
            if new:
                overlaps += bool({c1[0]+c1[1]*t for t in B} &
                                 {c2[0]+c2[1]*t for t in B})
                reflections += c1[1]*c2[1] < 0
    assert count and overlaps and reflections
    print(f"{count} pairs of copies, including {overlaps} overlapping and "
          f"{reflections} oppositely oriented pairs.")
    # In the rank-one certificate primes 5, 2, 3 each hit one pair of roots.
    assert sorted(j-i for i, j in combinations((-10, -5, -2), 2)) == [3, 5, 8]
    squares = {i*i % 5 for i in range(1, 5)}
    assert 2 not in squares
    for i in range(25):
        if i % 5:
            assert (i+10) % 5 == (i+5) % 5
        else:
            assert (i+10) % 25 or (i+5) % 25


def interpolate(values):
    """Integer coefficients in the power basis from evaluations at 0, 1, ..."""
    n = len(values)
    basis = [1]
    out = [0]*n
    for i in range(n):
        term, rem = divmod(values[0], factorial(i))
        assert not rem
        for j, v in enumerate(basis):
            out[j] += term*v
        basis = [u-i*v for u, v in zip([0]+basis, basis+[0])]
        values = [b-a for a, b in zip(values, values[1:])]
    return out


def polynomial(B, copies):
    rows = [interpolate([phi(B, copies, i, j) for j in range(3)]) for i in range(5)]
    out = {(i, j): c for j, values in enumerate(zip(*rows))
           for i, c in enumerate(interpolate(values)) if c}
    assert out[4, 1] == -4
    R = max(r+d*i for r, d in copies for i in B)
    L = B[-1]
    assert sum(abs(c)*R**i*L**(2*j) for (i, j), c in out.items()) <= 1000*R**4*L**2
    for x, y in ((-21, 4), (7, -15)):
        assert sum(c*x**i*y**j for (i, j), c in out.items()) == phi(B, copies, x, y)
    return out


def kernel_vector(matrix):
    """Fraction-free elimination, followed by rational back substitution."""
    width = len(matrix[0])
    rows = len(matrix)
    pivots = []
    previous = 1
    for j in range(width):
        i = len(pivots)
        k = next((k for k in range(i, rows) if matrix[k][j]), None)
        if k is None:
            continue
        matrix[i], matrix[k] = matrix[k], matrix[i]
        pivot = matrix[i]
        for k in range(i+1, rows):
            row = matrix[k]
            if not row[j] and pivot[j] == previous:
                continue
            for z in range(j+1, width):
                a, rem = divmod(pivot[j]*row[z]-row[j]*pivot[z], previous)
                assert not rem
                row[z] = a
            row[j] = 0
        pivots.append(j)
        previous = pivot[j]
    v = [Q(0)]*width
    v[next(j for j in range(width) if j not in pivots)] = Q(1)
    for i, j in reversed(list(enumerate(pivots))):
        v[j] = -sum(x*y for x, y in zip(matrix[i], v))/matrix[i][j]
    den = lcm(*(x.denominator for x in v))
    return [int(x*den) for x in v]


def auxiliary():
    s = 10
    m = 2*s+1
    F = polynomial((0, 1, 2, 5), ((0, 1), (12, -2)))
    box = [(i, j) for i in range(m) for j in range(s-1)]
    matrix = [[F.get((i-k, j-h), 0) for k, h in box]
              for i in range(4, m) for j in range(s+1)]
    assert len(matrix) == 187 and len(box) == 189
    v = kernel_vector(matrix)
    product = defaultdict(int)
    for (i, j), c in zip(box, v):
        for (k, h), f in F.items():
            product[i+k, j+h] += c*f
    assert all(not c for (i, j), c in product.items() if 4 <= i < m)
    assert any(c for (i, j), c in product.items() if i >= m)
    assert any(c for (i, j), c in product.items() if i < 4)
    print("Exact auxiliary polynomial checked at s = 10.")


def random_inputs():
    rng = Random(541129)
    for _ in range(1000):
        B = (0, *sorted(rng.sample(range(1, 1000), 3)))
        L = B[-1]
        h, k = rng.randint(1, 120), rng.randint(1, 120)
        copies = ((rng.randrange(100), h), (L*k+rng.randrange(100), -k))
        polynomial(B, copies)
        v, w = rng.randrange(-10**8, 10**8), rng.randint(1, 500)
        g = gcd(v, w)
        check_duplicate(B, v//g, w//g)
    print("1000 weighted coefficient bounds and duplication checks passed.")


if __name__ == "__main__":
    arithmetic()
    examples()
    random_inputs()
    auxiliary()
