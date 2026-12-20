#!/usr/bin/env python3
"""Emit a small Lean proof for a supplied table. No search is run here."""
from math import gcd
from pathlib import Path
import sys


def packed(data):
    # For each c, concatenate the 97-bit rows at b = 0,...,c-1.
    # Bit d of row b,c allows 0,b,c,d. Only b<c<d is queried.
    masks = [0] * 97
    for c in range(2, 96):
        for b in range(1, c):
            for d in range(c+1, 97):
                i, j = min((b, c), (d-c, d-b))
                g = gcd(i, j, d)
                if not data[(d//g*97 + j//g)*97 + i//g]:
                    masks[c] |= 1 << (97*b+d)
    return masks


def emit(data):
    if len(data) != 97**3 or max(data) > 1:
        raise ValueError("Unexpected arithmetic table")
    masks = packed(data)
    if sum(m.bit_count() for m in masks) != 80676:
        raise ValueError("Unexpected count of allowed triples")

    def tree(i, j):
        if i == j:
            return hex(masks[i])
        k = (i+j)//2
        return f"(if c ≤ {k} then {tree(i,k)} else {tree(k+1,j)})"

    def case(row, i):
        return f"walk {row} 12 7 [{i},0] (2^97-2^{i+1})"

    # Only the first choice is split into lemmas, to limit kernel memory.
    # Definitional equality checks that these are exactly all branches.
    cases = range(1, 13)
    print("import StrongRudin.PivotAverages\nnamespace StrongRudin.Search")
    print("set_option maxRecDepth 100000\nset_option maxHeartbeats 50000000")
    print("def cols (c : Nat) : Nat :=\n  " + tree(0, 96))
    print("def table (b c : Nat) : Nat := (cols c >>> (97*b)) &&& (2^97-1)")
    print("theorem splitFirst (t : Rows)")
    rhs = "true"
    for i in cases:
        print(f"    (h{i} : {case('t',i)} = true)")
        rhs = f"({case('t',i)} && {rhs})"
    print("    : check t 12 8 = true := by")
    print("  change " + rhs + " = true")
    print("  rw [" + ", ".join(f"h{i}" for i in cases) + "]\n  rfl")
    for i in cases:
        print(f"theorem pass{i} : {case('table',i)} = true := by decide +kernel")
    print("theorem small_pass : check table 12 8 = true := splitFirst table",
          *(f"pass{i}" for i in cases))
    print("""theorem small_certificate (h : Arithmetic 8 12 table) :
    Certificate 8 12 := ⟨table, small_pass, h⟩
theorem record_pass : RecordBlock.Small table := by
  have h : ∀ k : Fin 4, RecordBlock.pass table (k.val+4) = true := by decide +kernel
  intro j lo hi
  have ok := h ⟨j-4,by omega⟩
  simpa only [Nat.sub_add_cancel lo] using ok
theorem joint_certificate (h : Arithmetic 8 12 table)
    (g : RecordBlock.Arithmetic table) : SmallCertificate :=
  ⟨table, small_pass, record_pass, h, g⟩
#print axioms joint_certificate
#check joint_certificate
#print axioms record_pass
#print axioms small_pass
#print axioms small_certificate
#check small_certificate
end StrongRudin.Search""")


if __name__ == "__main__":
    emit(Path(sys.argv[1]).read_bytes())
