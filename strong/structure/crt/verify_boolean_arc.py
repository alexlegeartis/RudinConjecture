#!/usr/bin/env python3
"""Exact finite certificate: no six nonzero Boolean points in Q^4
have every four linearly independent.

No floating arithmetic and no mathematical package dependencies.
"""
from itertools import combinations, permutations
from pathlib import Path
import json


def permutation_sign(p):
    return (-1) ** sum(p[i] > p[j] for i in range(4) for j in range(i + 1, 4))


SIGNED_PERMUTATIONS = [(p, permutation_sign(p)) for p in permutations(range(4))]


def determinant(rows):
    return sum(
        sign * rows[0][p[0]] * rows[1][p[1]] * rows[2][p[2]] * rows[3][p[3]]
        for p, sign in SIGNED_PERMUTATIONS
    )


def main():
    vectors = {n: tuple((n >> i) & 1 for i in range(4)) for n in range(1, 16)}
    det = {quad: determinant([vectors[n] for n in quad]) for quad in combinations(vectors, 4)}
    six_arcs = []
    witnesses = {}
    checked = 0
    for six in combinations(vectors, 6):
        checked += 1
        for quad in combinations(six, 4):
            if det[quad] == 0:
                witnesses[','.join(map(str, six))] = list(quad)
                break
        else:
            six_arcs.append(six)
    five_arcs = [five for five in combinations(vectors, 5)
                 if all(det[quad] != 0 for quad in combinations(five, 4))]
    result = {
        'statement': 'No six nonzero vectors of {0,1}^4 have every four linearly independent over Q.',
        'arithmetic': 'Exact integer determinant via 24-term Leibniz formula.',
        'vectors': {str(k): list(v) for k, v in vectors.items()},
        'four_subsets_checked': len(det),
        'six_subsets_checked': checked,
        'six_arcs': six_arcs,
        'five_arcs_count': len(five_arcs),
        'five_arc_example': five_arcs[0] if five_arcs else None,
        'dependent_four_witness_for_every_six': witnesses,
    }
    out = Path(__file__).with_name('boolean_arc_exact.json')
    out.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({k: v for k, v in result.items()
                      if k not in {'vectors', 'dependent_four_witness_for_every_six'}}, indent=2))


if __name__ == '__main__':
    main()
