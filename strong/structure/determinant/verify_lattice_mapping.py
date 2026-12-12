#!/usr/bin/env python3
"""Independent check of the map from arbitrary roots to the positive lattice.

The algebraic proof is in positive_lattice_reduction.md. This script checks
every four-element subset of roots 1,...,26 and three explicit examples.
"""
from functools import reduce
from itertools import combinations
from math import gcd
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'crt'))
from lattice_optimizer import shape_invariant, minimize_positive_lattice, optimize_shape


def main():
    checked = 0
    for roots in combinations(range(1, 27), 4):
        u = roots[0]
        v = reduce(gcd, (x-u for x in roots[1:]))
        offsets = [(x-u)//v for x in roots]
        H = offsets[-1]
        _, G, s = shape_invariant(offsets)
        square_difference_gcd = reduce(gcd, (x*x-u*u for x in roots[1:]))
        original_span = (roots[-1]**2-u*u)//square_difference_gcd
        delta = gcd(2*u, v)
        c, h = 2*u//delta, v//delta
        R = reduce(gcd, (d*(c+h*d) for d in offsets[1:]))
        assert G % R == 0
        assert square_difference_gcd == v*delta*R
        C, K = (G//R)*c, (G//R)*h
        assert (C-s*K) % G == 0
        assert H*(C+H*K)//G == original_span
        best = minimize_positive_lattice(H, G, s)
        assert H*best['objective'] % G == 0
        assert H*best['objective']//G <= original_span
        checked += 1
    examples = [optimize_shape(ds) for ds in
                ([0, 2, 3, 5], [0, 14, 65, 170], [0, 105, 156, 170])]
    result = {
        'arbitrary_four_root_sets_checked': checked,
        'scope': 'Every four-subset of roots 1 through 26: exact gcd, lattice map, equal span, and optimized span bound.',
        'comparison_examples': examples,
    }
    Path(__file__).with_name('lattice_mapping_independent.json').write_text(
        json.dumps(result, indent=2)+'\n')
    print(json.dumps({'root_sets_checked': checked, 'all_checks_passed': True}))


if __name__ == '__main__':
    main()
