#!/usr/bin/env python3
"""Rational checks and branch counts for fourth-roots and weighted-signs."""

from fractions import Fraction as F
from itertools import product
from math import gcd

from check_window import lower, upper

if not __debug__:
    raise SystemExit("Run this verifier with assertions enabled.")


def local_counts():
    # Label 0, infinity, or 1 for the one coordinate with larger valuation.
    # An empty label means the valuations are equal.
    pairs = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
    labels = ["0", "inf", "1"]
    states = []
    for signs in product([-1, 1], repeat=3):
        s = signs + (1,)
        w = [sum(2*(s[a] == s[b]) for a, b in row) for row in pairs]
        if max(w) == min(w):
            states.append((None, 0))
        else:
            assert sorted(w) == [0, 0, 4]
            states.append((labels[w.index(4)], 4))
    assert states.count((None, 0)) == 5
    assert all(states.count((i, 4)) == 1 for i in labels)
    for n in range(1, 12):
        # Keep only paths with nonempty labels. Missing paths contribute
        # zero with the same denominator 8*4^n.
        states = [(label, a*w) for prev, w in states if prev == "1"
                  for label, a in zip(["1", "inf", "0", "0"], [2, 2, 1, 1])]
        assert F(len(states), 8*4**n) == F(1, 2**(2*n+1))
        assert F(sum(w for _, w in states), 24*4**n) == F(1, 2**(n+1))
    # Direct examples at odd primes with four fourth roots of one.
    for p in (5, 13, 17, 29, 37, 41, 97):
        roots = [t for t in range(p) if pow(t, 4, p) == 1]
        assert len(roots) == 4
        for t in roots:
            a = 2*(t*t+1)
            b = (t+1)**2
            assert a-b == (t-1)**2
            assert (b % p == 0) == (t == p-1)
            assert ((a-b) % p == 0) == (t == 1)
            assert (a % p == 0) == (t not in (1, p-1))


def refined_counts():
    # Track reductions, ramification and integral orders through two steps.
    # A branch with ordinary reduction has the empty label.
    def step(state):
        label, e, order = state
        if label == "1":
            return [(s, e, m*order) for s, m in
                    zip(("1", "inf", "0", "0"), (2, 2, 1, 1))]
        return [(None, e*4//gcd(4, order), 0)]*4

    def cost(order):
        if not order:
            return F(0)
        return (F(1, 12), F(3, 4), F(1, 2), F(3, 4))[order % 4]

    for e, m in product([1, 2], range(65)):
        states = [(l if m else None, e, m) for l in ("0", "1", "inf")]
        for _ in range(2):
            states = [s for u in states for s in step(u)]
        h = sum(F(a, b) for label, b, a in states if label == "inf")/48
        s = 1-sum(F(1, b) for label, b, a in states if not label)/48
        assert h == F(m, 12*e)
        assert s == 1-F(1, e)+cost(m)/e

    # The sole collision affects the pair (0,1). It can only increase
    # the range. Count the resulting pole orders and local costs.
    pairs = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
    for u in range(9):
        h = s = F(0)
        for signs in product([-1, 1], repeat=3):
            t = signs+(1,)
            a = [sum((2*u+int((i, j) == (0, 1)))*(t[i] == t[j])
                     for i, j in ps) for ps in pairs]
            assert sorted(a)[0] == sorted(a)[1]
            w = max(a)-min(a)
            h += F(w, 96)
            s += cost(w)/8
        assert h == F(u, 8)+F(1, 24)
        assert s <= F(u, 32)+F(3, 8)

    v = 10*upper(3*500**2, 2*495)-F(79, 10)
    for a, margin in [(3, 31), (F(5, 2), 101), (F(7, 3), 124),
                      (F(9, 4), 136), (F(21, 10), 157), (2, 171),
                      (F(3, 2), 241), (1, 300)]:
        a = F(a)
        cost_gap = (17*a-1)/40
        cost_two = (33*a+1)/8
        assert cost_gap == F(2, 5)*a/2+F(3, 5)*(3*a/8-F(1, 24))
        assert cost_gap >= F(1, 40)+3*a/8
        assert cost_two == 25*a/4-5*cost_gap
        assert (4-a)*3610/32-cost_gap*v-cost_two*upper(2) > margin
        assert (4-a)*4/32 > cost_gap*F(10, 500)
    assert 5*(1+7*upper(2)) < 31
    assert F(3, 2)+212*F(9, 8) == 240


def scalars():
    # The five-point Vandermonde constant is 3 sqrt(21)/38416.
    assert 2*lower(38416)-upper(189) > F(158, 10)
    assert 7500*lower(2) > 5198
    for limit, logq, thresholds in [
            (220, F(2205), (F(6), F(38))),
            (430, 7500*lower(2), (F(93), F(150))),
            (500, F(6296), (F(125), F(192)))]:
        for alpha, threshold in zip([F(2), F(3, 2)], thresholds):
            slope = F(1, 8) - alpha/32
            cost = F(1, 40) + alpha/2
            for k in range(13, limit+1):
                v = 10*upper(3*k*k, 2*(k-5)) - F(79, 10)
                assert slope*logq/2 - cost*v - 8*alpha*upper(2) > threshold
            assert 5*slope > cost*10/limit
    assert F(3, 2)+132*F(9, 8) == 150
    assert F(3, 2)+169*F(9, 8) < 192
    # Three iterations, slope three and ordinary two-coordinate height.
    v = 10*upper(3*500**2, 2*(500-5))-F(79, 10)
    assert F(5, 256)*6296-F(121, 80)*v-31*upper(2) > 13
    assert F(5, 256)*F(23, 2) > F(121, 80)*F(10, 500)
    # Size of the first and selected heights in the variable-depth case.
    assert 7500*lower(2)/2 > 2599 > 5*430
    assert (F(2599, 2) - upper(2599)) > 1290
    assert 2599*F(1, 50) > upper(2599)
    assert 1290 > (50*upper(2))**2
    assert 10*upper(25, 24)+22*upper(10, 9)+4+4*upper(2) < 10
    assert 8*F(10, 9)**2 < 10


if __name__ == "__main__":
    local_counts()
    refined_counts()
    scalars()
    print("Verified fourth-root branches and all scalar height estimates.")
