from hashlib import sha256
import json,lzma,sys
from pathlib import Path
q=Path(sys.argv[1]).read_bytes()
assert sha256(q).hexdigest()=="d62344e9e98fdfe9afd88843e416e33f2d5f92a0bbe5bf13bd360183c0e11553"
raw=lzma.decompress(q)
assert sha256(raw).hexdigest()=="1d220142a32c9962ca80e52cdb895cddcedb0dfa501a9f839ae185ad900f0abd"
D=[(k,int(v,16)) for k,v in json.loads(raw)]
assert len(D)==644 and [k for k,_ in D]==sorted({k for k,_ in D})
p=Path(sys.argv[2]).read_bytes()
assert sha256(p).hexdigest()=="28ee9521b20fa0b7b2f3737f43cc413e93b9690e5f5b3424936b4c972809fdb3"
rows=json.loads(lzma.decompress(p))["rows"]
pairs=[(1024*b+c,int(m,16)) for b,c,m in rows]
assert [k for k,_ in pairs]==[k for k,_ in D]
assert all(a & b == b for (_,a),(_,b) in zip(D,pairs))
print("import Sibling300")
print()
print("namespace StrongRudin.Search.Sibling300")
print("set_option exponentiation.threshold 4096")
print("set_option maxRecDepth 50000")
print("set_option maxHeartbeats 50000000")
print("set_option Elab.async false")
defs=[]
def tree(lo,hi):
    if lo>=hi:return "CutTree.empty"
    m=(lo+hi)//2; k,mask=D[m]
    term=f"(CutTree.node {k} {hex(mask)} {tree(lo,m)} {tree(m+1,hi)})"
    if 7<=hi-lo<=14:
        name=f"recordedPart{lo}"
        defs.append(f"def {name} : CutTree := {term}")
        return name
    return term
lit=tree(0,len(D))
for h in defs:print(h)
print("def oracle300 : CutTree := "+lit)
print("def archived300 (b c : Nat) := (2^708-1) ^^^ cutAt oracle300 (1024*b+c)")
checks=[]
def prove(lo,hi):
    if lo>=hi:return
    if 7<=hi-lo<=14:
        h=f"archiveChunk{lo}"
        print(f"private theorem {h} : verifyTree archived300 rowChunk{lo} = true := by decide +kernel")
        checks.append(h)
        return
    m=(lo+hi)//2; k,raw=pairs[m]
    h=f"archiveNode{m}"
    print(f"private theorem {h} : ((archived300 ({k}/1024) ({k}%1024) &&& {raw}) == 0) = true := by decide +kernel")
    checks.append(h)
    prove(lo,m);prove(m+1,hi)
prove(0,len(D))
print("theorem archived300_checked : verifyRaw archived300 = true := by")
print("  simp only [verifyRaw,literals,verifyTree,"+", ".join(checks)+", Bool.and_self]")
print("""
/-- Closure on the recorded row table, with no claim about C++ arithmetic. -/
theorem archived300_no_eight
    (m : Nat → Nat) (prefix300 : m 0=0 ∧ m 1=101 ∧ m 2=102 ∧ m 3=300)
    (inc : ∀ i j, i<j → j≤7 → m i<m j)
    (deadlines : ∀ i, i≤7 → m i≤101*i)
    (allGood : ∀ i j k l, i<j → j<k → k<l → l≤7 →
        ok archived300 (m i) (m j) (m k) (m l) = true) : False :=
  no_eight_of_verified archived300_checked m prefix300 inc deadlines allGood

def archivedSeven (i : Nat) : Nat :=
  match i with
  | 0 => 0 | 1 => 101 | 2 => 102 | 3 => 300
  | 4 => 305 | 5 => 442 | _ => 601

/-- The recorded-row table still permits this exact seven-hit control. -/
theorem archived300_seven_control :
    (∀ i : Fin 7, archivedSeven i.val ≤ 101*i.val) ∧
    (∀ i j : Fin 7, i.val<j.val → archivedSeven i.val < archivedSeven j.val) ∧
    (∀ i j k l : Fin 7, i.val<j.val → j.val<k.val → k.val<l.val →
      ok archived300 (archivedSeven i.val) (archivedSeven j.val)
        (archivedSeven k.val) (archivedSeven l.val) = true) := by decide +kernel

#print axioms archived300_checked
#print axioms archived300_no_eight
#print axioms archived300_seven_control

end StrongRudin.Search.Sibling300
""",end="")

