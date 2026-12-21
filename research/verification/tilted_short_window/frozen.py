import hashlib, runpy, sys
from pathlib import Path
p, blob = sys.argv[1:]
raw = Path(blob).read_bytes()
assert len(raw) == 97**3 and set(raw) <= {0,1}
assert hashlib.sha256(raw).hexdigest() == "089cba5eb65eedb2a62b161aa8a1a545e8de9cdb0d914c4770226927eb5cf613"
masks = runpy.run_path(p)["packed"](raw)
assert sum(m.bit_count() for m in masks) == 80676
def tree(i,j):
    if i == j:
        return hex(masks[i])
    k = (i+j)//2
    return f"(if c ≤ {k} then {tree(i,k)} else {tree(k+1,j)})"

print("namespace StrongRudin.Tilted.FrozenNinetySix")
print("set_option maxRecDepth 100000")
print("set_option maxHeartbeats 80000000")
print("set_option Elab.async false")
print("def cols (c : Nat) : Nat := " + tree(0,96))
print("def row (b c : Nat) : Nat := (cols c >>> (97*b)) &&& (2^97-1)")
print("theorem packed_submask : verifySubmask 63 row Search.SixtyThree.row = true := by decide +kernel")
print("theorem submask : Tilted.Submask 63 row Search.SixtyThree.row := submask_of_verified packed_submask")
print("#print axioms StrongRudin.Tilted.FrozenNinetySix.packed_submask")
print("#print axioms StrongRudin.Tilted.FrozenNinetySix.submask")
print(r"""
theorem safe {K : Nat} {n : Nat → Nat} {q A : Int} {allow : Int → Int → Bool}
    (inc : ∀ i j, i<j → j<K → n i<n j)
    (qpos : 0 < q) (eight : 8 ∣ q) (neq : q ≠ 24) (qcap : q ≤ 2^4000)
    (cop : Int.gcd A q = 1) (hit : ∀ i<K, rooted (A+q*(n i:Int)))
    (guard : ∀ i<K, allow q (A+q*(n i:Int)) = true)
    (recordSafe : RecordAccept row K n) (nineSafe : NineAccept row allow) :
    Tilted.Safe Search.SixtyThree.row K n :=
  sixtyThree_safe_of_verified packed_submask inc qpos eight neq qcap cop hit guard
    recordSafe nineSafe

theorem exclude {K : Nat} {n : Nat → Nat} {q A : Int} {allow : Int → Int → Bool}
    (lo : 5 ≤ K) (hi : K ≤ 21) (inc : ∀ i j, i<j → j<K → n i<n j)
    (span : n (K-1)≤Tilted.record K)
    (qpos : 0 < q) (eight : 8 ∣ q) (neq : q ≠ 24) (qcap : q ≤ 2^4000)
    (cop : Int.gcd A q = 1) (hit : ∀ i<K, rooted (A+q*(n i:Int)))
    (guard : ∀ i<K, allow q (A+q*(n i:Int)) = true)
    (recordSafe : RecordAccept row K n) (nineSafe : NineAccept row allow) : False :=
  Search.SixtyThree.exclude lo hi n inc span
    (safe inc qpos eight neq qcap cop hit guard recordSafe nineSafe)

#print axioms StrongRudin.Tilted.FrozenNinetySix.safe
#print axioms StrongRudin.Tilted.FrozenNinetySix.exclude
""")
print("end StrongRudin.Tilted.FrozenNinetySix")
