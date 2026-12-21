from hashlib import sha256
import json,lzma,pathlib,sys
p=pathlib.Path(sys.argv[1])
x=p.read_bytes(); assert sha256(x).hexdigest()=="cba3843aa4490193b4b857de16b6d6218a556616b25b769f50ef878856bdcab0"
raw=lzma.decompress(x); assert sha256(raw).hexdigest()=="54ccb403f89b3e643adb7496b01492477040ff0d27805f46795b57b5f729c67a"
D=json.loads(raw)
assert len(D)==147 and [i for i,m in D]==sorted({k for k,_ in D})
L=[0,101,102,296,342,345,347,350,355,358,359,1111,1212,1313,1413,1514,1613,1710,1816,1918,2017]
treeDef=[]
def tree(lo,hi):
    if hi==lo:return "0"
    if hi==lo+1:
        k,m=D[lo];return f"(if n == {k} then {m} else 0)"
    mid=(hi+lo)//2
    value=f"(if n ≤ {D[mid-1][0]} then {tree(lo,mid)} else {tree(mid,hi)})"
    if hi-lo in range(5,10):
        name=f"recordedPart{lo}"
        treeDef.append(f"def {name} (n : Nat) : Nat := {value}")
        return "("+name+" n)"
    return value
value=tree(0,len(D));treeDef.append("def recorded (n : Nat) : Nat := "+value)
decl=[f"theorem checked{i} : fromIndex {i}=true := by decide +kernel" for i in range(21)]
decl.append("theorem all_indices : ∀ i : Nat, i<21 → fromIndex i = true")
decl.extend(f"  | {i}, _ => checked{i}" for i in range(21))
decl.append("  | i+21, hi => by omega")
source="import StrongRudin.Checker\nimport WindowTests\n\nnamespace StrongRudin.Search.RecordedShort296\nset_option autoImplicit false\nset_option maxRecDepth 30000\nset_option maxHeartbeats 12000000\nset_option Elab.async false\nset_option exponentiation.threshold 4096\n\n@TREE@\n\ndef absentInArchive (shape : Shape) : Bool :=\n  !((recorded (2021*shape.1+shape.2.1)).testBit shape.2.2)\n\ndef control (i : Nat) : Nat :=\n  match i with\n  @LABELS@\n\ndef shapeAt (i j k l : Nat) : Shape :=\n  let a := control i\n  key (control j-a) (control k-a) (control l-a)\n\ndef good (i j k l : Nat) : Bool :=\n  let shape := shapeAt i j k l\n  absentInArchive shape && !(decide (shape=(1,2,3) ∨ shape=(1,2,4)))\n\ndef fromIndex (i : Nat) : Bool :=\n  (List.range 21).all (fun j =>\n    if i<j then (List.range 21).all (fun k =>\n      if j<k then (List.range 21).all (fun l =>\n        if k<l then good i j k l else true) else true) else true)\n\n@BLOCKS@\n\ntheorem archivedAllowed_and_no_0123_0124\n    {i j k l : Nat} (ij : i<j) (jk : j<k) (kl : k<l) (tail : l<21) :\n    good i j k l = true := by\n  have a := List.all_eq_true.mp (all_indices i (by omega)) j (List.mem_range.mpr (by omega))\n  rw [if_pos ij] at a\n  have b := List.all_eq_true.mp a k (List.mem_range.mpr (by omega))\n  rw [if_pos jk] at b\n  have c := List.all_eq_true.mp b l (List.mem_range.mpr tail)\n  rwa [if_pos kl] at c\n\ntheorem strict_order : ∀ i j : Fin 21, i.val<j.val → control i.val < control j.val :=\n  by decide +kernel\n\ntheorem valid_control : StrongRudin.WindowTests.Valid control := by\n  intro i hi\n  exact (by decide +kernel : ∀ t : Fin 21, control t.val ≤ 101*t.val) ⟨i,by omega⟩\n\ntheorem only_short_violation {i : Nat} (hi : i≤20) :\n    control i + 600 < 96*i ↔ i=10 :=\n  (by decide +kernel : ∀ t : Fin 21, control t.val + 600 < 96*t.val ↔ t.val=10)\n    ⟨i,by omega⟩\n\ntheorem violation_defect : 96*10-control 10=601 := by decide +kernel\n\ntheorem not_short : ¬StrongRudin.WindowTests.Short control := by\n  intro h\n  have q := h 10 (by decide)\n  exact (Nat.not_lt_of_ge (by simpa [Nat.add_comm] using q))\n    ((only_short_violation (by decide : 10≤20)).mpr rfl)\n\n/-- The strict slope-96 reversed prefix exists at the violated cutoff,\nwhile the full forward list still satisfies the stride-101 deadline. -/\ntheorem fast_at_first_violation :\n    StrongRudin.WindowTests.Fast (StrongRudin.WindowTests.back control 10) 10 ∧\n    StrongRudin.WindowTests.back control 10 10 + 600 < 96*10 := by\n  constructor\n  · intro i positive hi\n    exact (by decide +kernel :\n      ∀ t : Fin 11, 1≤t.val → StrongRudin.WindowTests.back control 10 t.val < 96*t.val)\n      ⟨i,by omega⟩ positive\n  · decide +kernel\n\ntheorem reverse_not_valid :\n    ¬StrongRudin.WindowTests.Valid (StrongRudin.WindowTests.back control 20) := by\n  intro R\n  exact (by decide +kernel :\n    ¬StrongRudin.WindowTests.back control 20 10 ≤ 101*10) (R 10 (by decide))\n\ndef minWidth (k : Nat) : Nat :=\n  ((List.range (22-k)).map (fun i => control (i+k-1)-control i)).foldl Nat.min 2021\n\ntheorem small_span_controls :\n    minWidth 5=12 ∧ minWidth 6=14 ∧ minWidth 7=17 ∧ minWidth 8=63 ∧ minWidth 9=257 :=\n  by decide +kernel\n\nend StrongRudin.Search.RecordedShort296\n\n#print axioms StrongRudin.Search.RecordedShort296.archivedAllowed_and_no_0123_0124\n#print axioms StrongRudin.Search.RecordedShort296.valid_control\n#print axioms StrongRudin.Search.RecordedShort296.strict_order\n#print axioms StrongRudin.Search.RecordedShort296.not_short\n#print axioms StrongRudin.Search.RecordedShort296.only_short_violation\n#print axioms StrongRudin.Search.RecordedShort296.fast_at_first_violation\n#print axioms StrongRudin.Search.RecordedShort296.reverse_not_valid\n#print axioms StrongRudin.Search.RecordedShort296.small_span_controls\n"
labels="| "+" | ".join(f"{i} => {x}" for i,x in enumerate(L[:-1]))+f" | _ => {L[-1]}"
print(source.replace("@TREE@","\n".join(treeDef)).replace("@LABELS@",labels).replace("@BLOCKS@","\n".join(decl)),end="")

