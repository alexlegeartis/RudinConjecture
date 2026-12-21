from hashlib import sha256
import json,lzma,pathlib,re,sys
base, census=map(pathlib.Path,sys.argv[1:])
x=base.read_bytes(); assert sha256(x).hexdigest()=="ee5d9267d6acb1e454be056c2da8b6a261e8b745d16a1e5ba001fd16897c7f3d"
raw=lzma.decompress(x); assert sha256(raw).hexdigest()=="28a1f5b8dc5a6bb9a68cf0bde1508d4bfed9053660133da3d3b2a13a087a8cba"
D=json.loads(raw)
assert len(D)==91 and [i for i,m in D]==sorted({k for k,_ in D})
text=census.read_bytes()
assert sha256(text).hexdigest()=="2d0bc6f11a7ac10028baf5d3dc4f4b98b71590329fba3d5bf1236db494c01367"
v=text.decode().strip()
assert len(v)==506 and re.fullmatch("[0-9a-f]+",v)
L=[0,101,102,296,404,505,603,705,801,907,1009,1110,1211,1309,1414,1515,1612,1715,1815,1914,2018]
treeDef=[]
def tree(lo,hi):
    if hi==lo:return "0"
    if hi==lo+1:
        k,m=D[lo];return f"(if n == {k} then {m} else 0)"
    mid=(hi+lo)//2
    value=f"(if n ≤ {D[mid-1][0]} then {tree(lo,mid)} else {tree(mid,hi)})"
    if hi-lo in range(5,9):
        name=f"recordedPart{lo}"
        treeDef.append(f"def {name} (n : Nat) : Nat := {value}")
        return "("+name+" n)"
    return value
value=tree(0,len(D));treeDef.append("def recorded (n : Nat) : Nat := "+value)
decl=[f"theorem checked{i} : fromIndex {i}=true := by decide +kernel" for i in range(21)]
decl.append("theorem all_indices : ∀ i : Nat, i<21 → fromIndex i = true")
decl.extend(f"  | {i}, _ => checked{i}" for i in range(21))
decl.append("  | i+21, hi => by omega")
source="import StrongRudin.Checker\n\nnamespace StrongRudin.Search.RecordedFrontier101\nset_option maxRecDepth 30000\nset_option maxHeartbeats 12000000\nset_option Elab.async false\nset_option exponentiation.threshold 4096\n\ndef firstRow : Nat := @FIRST@\ndef nextOffsets : Nat := choices 101 3 17 firstRow\ndef unresolvedOffsets (a : Nat) : Bool :=\n  nextOffsets.testBit a && !(decide (a=300 ∨ a=302 ∨ a=303))\n\ntheorem nextCount : ((List.range 304).filter (fun a => nextOffsets.testBit a)).length = 131 :=\n  by decide +kernel\ntheorem unresolvedCount : ((List.range 304).filter unresolvedOffsets).length = 128 :=\n  by decide +kernel\n\ntheorem top_choices {a : Nat} (lo : 297≤a) (hi : a≤303)\n    (h : nextOffsets.testBit a = true) : a=300 ∨ a=302 ∨ a=303 := by\n  have cases : a=297 ∨ a=298 ∨ a=299 ∨ a=300 ∨ a=301 ∨ a=302 ∨ a=303 := by omega\n  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl\n  · rw [show nextOffsets.testBit 297 = false by decide +kernel] at h\n    contradiction\n  · rw [show nextOffsets.testBit 298 = false by decide +kernel] at h\n    contradiction\n  · rw [show nextOffsets.testBit 299 = false by decide +kernel] at h\n    contradiction\n  · exact Or.inl rfl\n  · rw [show nextOffsets.testBit 301 = false by decide +kernel] at h\n    contradiction\n  · exact Or.inr (Or.inl rfl)\n  · exact Or.inr (Or.inr rfl)\n\ntheorem unresolved_le_296 {a : Nat} (hi : a≤303) (h : unresolvedOffsets a = true) : a≤296 := by\n  by_cases bound : a≤296\n  · exact bound\n  · unfold unresolvedOffsets at h\n    rw [Bool.and_eq_true] at h\n    have aTop := top_choices (by omega : 297≤a) hi h.1\n    simp [aTop] at h\n\ntheorem next296 : nextOffsets.testBit 296 = true := by decide +kernel\n\n@TREE@\n\ndef markedRecorded (shape : Shape) : Bool :=\n  (recorded (2021*shape.1+shape.2.1)).testBit shape.2.2\n\ndef control (i : Nat) : Nat :=\n  match i with\n  @LABELS@\n\ndef good (i j k l : Nat) : Bool :=\n  let a := control i\n  !(markedRecorded (key (control j-a) (control k-a) (control l-a)))\n\ndef fromIndex (i : Nat) : Bool :=\n  (List.range 21).all (fun j =>\n    if i<j then (List.range 21).all (fun k =>\n      if j<k then (List.range 21).all (fun l =>\n        if k<l then good i j k l else true) else true) else true)\n\n@BLOCKS@\n\ntheorem recordedControl_safe {i j k l : Nat} (ij : i<j) (jk : j<k) (kl : k<l) (tail : l<21) :\n    good i j k l = true := by\n  have a := List.all_eq_true.mp (all_indices i (by omega)) j (List.mem_range.mpr (by omega))\n  rw [if_pos ij] at a\n  have b := List.all_eq_true.mp a k (List.mem_range.mpr (by omega))\n  rw [if_pos jk] at b\n  have c := List.all_eq_true.mp b l (List.mem_range.mpr tail)\n  rwa [if_pos kl] at c\n\ntheorem recordedControl21 :\n    control 0=0 ∧ control 1=101 ∧ control 2=102 ∧ control 3=296 ∧\n    (∀ i : Fin 21, control i.val ≤ 101*i.val) ∧\n    (∀ i j : Fin 21, i.val<j.val → control i.val < control j.val) ∧\n    (∀ i j k l : Fin 21, i.val<j.val → j.val<k.val → k.val<l.val →\n      good i.val j.val k.val l.val = true) := by\n  refine ⟨by decide,by decide,by decide,by decide,by decide +kernel,by decide +kernel,?_⟩\n  intro i j k l ij jk kl\n  exact recordedControl_safe ij jk kl l.isLt\n\nend StrongRudin.Search.RecordedFrontier101\n\n#print axioms StrongRudin.Search.RecordedFrontier101.nextCount\n#print axioms StrongRudin.Search.RecordedFrontier101.unresolvedCount\n#print axioms StrongRudin.Search.RecordedFrontier101.unresolved_le_296\n#print axioms StrongRudin.Search.RecordedFrontier101.recordedControl21\n"
print(source.replace("@FIRST@","0x"+v).replace("@TREE@","\n".join(treeDef)).replace("@LABELS@", " | ".join(f"{i} => {x}" for i,x in enumerate(L[:-1])).join(["| "," | _ => "+str(L[-1])])).replace("@BLOCKS@","\n".join(decl)),end="")

