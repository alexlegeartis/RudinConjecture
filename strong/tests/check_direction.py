"""Verify the genus-three certificate and trace formulas in selmer-direction.tex."""

from fractions import Fraction
from itertools import combinations
from math import comb, factorial, gcd, isqrt, prod

from check_selection import add_vector, exponent, square_class

if not __debug__:
    raise RuntimeError("The descent certificate requires Python assertions")


def values(n, t):
    b = [t+i for i in n]
    if 0 in b:
        b[b.index(0)] = prod(x for x in b if x)
    return b


def check_upper(n):
    columns = [(-1, set(range(k))) for k in (2, 4, 6)]
    primes = (2, 3, 5, 7, 11, 13, 17, 19)
    for x, y in combinations(n, 2):
        gap = y-x
        for p in primes:
            while gap % p == 0:
                gap //= p
        assert gap == 1
    for p, count in zip(primes, (5, 5, 5, 5, 2, 2, 1, 1)):
        pivots = {}
        add_vector(pivots, set(range(8)))
        for i, j in combinations(range(8), 2):
            if (n[j]-n[i]) % p == 0 and add_vector(pivots, {i, j}):
                columns.append((p, {i, j}))
        assert len(pivots) == 1+count
    assert len(columns) == 29

    points = {
        2: (0, -3, -8, -15, -24, -35, -63, -1),
        3: (0, -3, -8, -24, -63),
        5: (0, -3, -8, -15, -35),
        7: (-3, -8),
        11: (-24,),
    }
    equations = {}
    for p, rank in zip(points, (8, 13, 18, 20, 21)):
        for t in points[p]:
            b = values(n, t)
            assert square_class(prod(b), p) == (0, 0, 0)
            row = {i for i, (q, mask) in enumerate(columns)
                   if sum(exponent(q, b[j], p) for j in mask) % 2}
            assert add_vector(equations, row)
        assert len(equations) == rank
    return len(columns) - len(equations)


def octal(vector):
    def digit(x):
        a, b, c = square_class(x*vector[0], 2)
        return a+2*b+4*c
    return "".join(str(digit(x)) for x in vector[1:])


def check_lower(n):
    branch = [values(n, -i) for i in n]
    roots = [isqrt(x+1) for x in n]
    assert all(r*r == x+1 for r, x in zip(roots, n))
    rows = [octal([x*y for x, y in zip(v, branch[0])]) for v in branch[1:7]]
    rows.append(octal(branch[0]))
    rows.append(octal([prod(x+y for y in roots if x != y) for x in roots]))
    rows.append(octal([5**(i % 2) for i in n]))
    assert rows == ["2452616", "6661667", "7412716", "0307004", "4452016",
                    "3432336", "3472376", "6317254", "4040440"]
    pivots = {}
    for row in rows:
        mask = int(row, 8)
        assert add_vector(pivots, {j for j in range(21) if mask >> j & 1})
    return len(pivots)-1


def check_trace():
    # The formal logarithmic derivative is computed by Newton sums.
    for w in [*range(-31, 0), *range(1, 69), 2**15, 2**25+1]:
        f, power = [Fraction(1)], [0]
        for j in range(1, 31):
            a = prod(1-i*w for i in range(j))
            f.append(2*f[-1]+Fraction((-2)**j*a, factorial(j)))
            assert f[j].denominator % 2 and f[j].numerator % 2 == 0
            power.append(-j*f[j]-sum(f[i]*power[j-i] for i in range(1, j)))
            assert power[j] == 2**j*(w**(j-1)-1)
        assert f[1] == 0


def check_halves():
    # Verify the polynomial identity and the Kummer evaluations for
    # positive and signed roots, including a drop in the degree of B.
    for n in (4, 6, 8, 10, 12):
        for r in (list(range(1, n+1)), list(range(1, n))+[-n*(n-1)//2]):
            poly = [1]
            for x in r:
                poly = [(r0*x + r1) for r0, r1 in zip(poly+[0], [0]+poly)]
            for t in range(n+1):
                a = sum(c*t**i for i, c in enumerate(poly[::2]))
                b = sum(c*t**i for i, c in enumerate(poly[1::2]))
                assert a*a-t*b*b == prod(x*x-t for x in r)
            for x in r:
                assert sum(c*x**(2*i) for i, c in enumerate(poly[1::2])) == \
                    prod(x+y for y in r if y != x)


def check_local():
    # Take the square roots congruent to 1 modulo 4 by a direct lift.
    count = 0
    for q in range(8, 161, 8):
        for a in range(1, 32, 8):
            if gcd(q, a) != 1:
                continue
            for n in ((0, 2, 3, 5), (0, 3, 7, 30, 50, 64),
                      (0, 3, 8, 15, 24, 35, 63, 120), (0, 4, 7, 8, 11, 17, 21, 29, 34, 39)):
                u = q * pow(a, -1, 32) % 32
                roots = [next(x for x in range(1, 16, 4)
                              if (x*x-1-u*i) % 32 == 0) for i in n]
                b = [prod((x+y)//2 for j, y in enumerate(roots) if i != j)
                     for i, x in enumerate(roots)]
                expected = [5**((i*(q//8)) % 2) for i in n]
                assert octal(b) == octal(expected)
                count += 1
    return count


if __name__ == "__main__":
    sample = (0, 3, 8, 15, 24, 35, 63, 120)
    assert check_upper(sample) == check_lower(sample) == 8
    check_trace()
    check_halves()
    tested = check_local()
    print("Rank 2, independent missing class, trace and halves verified.")
    print("Local formulas checked on", tested, "examples.")
