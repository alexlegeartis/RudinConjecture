import math,hashlib,sys
from pathlib import Path
raw=Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(raw).hexdigest()=="089cba5eb65eedb2a62b161aa8a1a545e8de9cdb0d914c4770226927eb5cf613"
def keep(b,c,d):
    if b+c>d:b,c=d-c,d-b
    g=math.gcd(b,c,d)
    if b//g>13 or (b//g,c//g,d//g)==(1,2,11): return True
    return not raw[((d//g)*97+c//g)*97+b//g]
masks=[0]*64
for c in range(2,63):
    masks[c]=sum(1<<(64*b+d) for b in range(1,c) for d in range(c+1,64) if keep(b,c,d))
def tree(i,j):
    if i==j:return hex(masks[i])
    k=(i+j)//2
    return f"(if c ≤ {k} then {tree(i,k)} else {tree(k+1,j)})"

print("namespace StrongRudin.Search.SixtyThree")
print("set_option maxRecDepth 100000\nset_option maxHeartbeats 80000000\nset_option Elab.async false")
print("def cols (c : Nat) : Nat := "+tree(0,63))
print("def row (b c : Nat) : Nat := ((cols c >>> (64*b)) &&& (2^64-1)) ||| (2^97-2^64)")
for k in (5,6,7,8):
    goal=f"walk row 9 {k-1} [0] (2^{9*k-33}-2)" if k<8 else "check row 9 7"
    print(f"theorem pass{k} : {goal} = true := by decide +kernel")
    print(f"#print axioms pass{k}")
print("/-- The realizable shape (0,1,2,11) is deliberately left live,\nincluding its mirror and every dilation that fits the old radius. -/\ntheorem keep01211 (g : Nat) (pos : 0<g) (fit : 11*g≤96) :\n    (row g (2*g)).testBit (11*g) = true ∧\n    (row (9*g) (10*g)).testBit (11*g) = true := by\n  have test : ∀ k : Fin 9, 0<k.val →\n      (row k.val (2*k.val)).testBit (11*k.val) = true ∧\n      (row (9*k.val) (10*k.val)).testBit (11*k.val) = true := by decide +kernel\n  exact test ⟨g,by omega⟩ pos\n#print axioms keep01211\n")
print("end StrongRudin.Search.SixtyThree")
