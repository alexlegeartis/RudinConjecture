import csv,hashlib,math,pathlib,sys
p=pathlib.Path(sys.argv[1]);raw=p.read_bytes()
assert hashlib.sha256(raw).hexdigest()=="1e051e4182948227f031a9a2ed81599b48814a30626c3fda6325bea5df94d227"
t=list(csv.DictReader(raw.decode().splitlines()))
K={}; cols=[0]*97
for item in t:
    b,c,d=[int(item[k]) for k in ("b","c","d")]
    k=(b,c,d)
    assert 0<b<c<d<=96 and b+c<=d and math.gcd(b,c,d)==1
    assert int(item["maxScale96"])==96//d and int(item["maxScale51"])==51//d
    branch=item["source"]
    assert k not in K and branch==("Fermat0123" if k==(1,2,3) else "unproved")
    K[k]=branch
    if branch=="unproved":cols[c]|=1<<(b*97+d)
assert len(K)==4774 and (1,2,11) not in K and K[(1,2,3)]=="Fermat0123"
def tree(a,b):
    if a==b:return hex(cols[a])
    m=(a+b)//2
    return f"(if c ≤ {m} then {tree(a,m)} else {tree(m+1,b)})"
packet="def candidateCols (c : Nat) : Nat :=\n  if c ≤ 96 then "+tree(0,96)+" else 0"
defs=[f"theorem col{c} : checkColumn {c}=true := by decide +kernel" for c in range(96)]
comb="theorem all_columns : ∀ c : Nat, c<96 → checkColumn c = true\n"
comb+="".join(f"  | {c}, _ => col{c}\n" for c in range(96))
comb+="  | n+96, hi => by omega\n"
lean="import Sparse96\n\nnamespace StrongRudin.Search.ShortPlan\nset_option autoImplicit false\nset_option Elab.async false\nset_option exponentiation.threshold 100000\nset_option maxRecDepth 20000\nset_option maxHeartbeats 8000000\n\n@packed@\n\ndef candidateKey : Shape → Bool\n  | (b,c,d) => decide (0 < b ∧ b < c ∧ c < d ∧ d ≤ 96) &&\n      (candidateCols c).testBit (97*b+d)\n\ndef fermatKey (k : Shape) : Bool := decide (k = (1,2,3))\ndef rosterKey (k : Shape) : Bool := fermatKey k || candidateKey k\ndef keepRoster (k : Shape) : Bool := !(rosterKey k)\n\ntheorem roster_sources (k : Shape) :\n    keepRoster k = false ↔ k = (1,2,3) ∨ candidateKey k = true := by\n  by_cases h : k = (1,2,3) <;> simp [keepRoster,rosterKey,fermatKey,h]\n\ndef checkWith (listed : Shape → Bool) (c : Nat) : Bool :=\n  let mask := cols c\n  (List.range (c-1)).all (fun b0 =>\n    (List.range (96-c)).all (fun d0 =>\n      let b := b0+1\n      let d := c+d0+1\n      mask.testBit (97*b+d) || listed (key b c d)))\n\ndef checkColumn (c : Nat) : Bool := checkWith rosterKey c\n\ntheorem checked_bit {b c d : Nat} (h : checkColumn c = true)\n    (hb : 0<b) (hc : b<c) (hd : c<d) (top : d≤96)\n    (live : keepRoster (key b c d) = true) :\n    (table b c).testBit d = true := by\n  have hb0 : b-1 ∈ List.range (c-1) := List.mem_range.mpr (by omega)\n  have hd0 : d-(c+1) ∈ List.range (96-c) := List.mem_range.mpr (by omega)\n  unfold checkColumn checkWith at h\n  have step := List.all_eq_true.mp (List.all_eq_true.mp h (b-1) hb0) (d-(c+1)) hd0\n  simp only at step\n  rw [show b-1+1=b by omega, show c+(d-(c+1))+1=d by omega] at step\n  have no : rosterKey (key b c d) = false := by simpa [keepRoster] using live\n  rw [no,Bool.or_false] at step\n  unfold table\n  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,\n    decide_eq_true (by omega : d < 97), step] <;> rfl\n\n@clauses@\n\ntheorem key_roster_to_bit {b c d : Nat} (hb : 0<b) (hc : b<c) (hd : c<d) (top : d≤96)\n    (live : keepRoster (key b c d) = true) :\n    (table b c).testBit d = true :=\n  checked_bit (all_columns c (by omega)) hb hc hd top live\n\ntheorem key_to_bit_of_sources {keep : Shape → Bool}\n    (fermat : keep (1,2,3) = false)\n    (remaining : ∀ k, candidateKey k = true → keep k = false)\n    {b c d : Nat} (hb : 0<b) (hc : b<c) (hd : c<d) (top : d≤96)\n    (live : keep (key b c d) = true) : (table b c).testBit d = true := by\n  apply key_roster_to_bit hb hc hd top\n  cases p : keepRoster (key b c d) with\n  | true => rfl\n  | false =>\n    rcases (roster_sources _).mp p with f | c'\n    · rw [f,fermat] at live\n      contradiction\n    · rw [remaining _ c'] at live\n      contradiction\n\ntheorem fermat_provenance :\n    fermatKey (1,2,3) = true ∧ candidateKey (1,2,3) = false ∧ keepRoster (1,2,3) = false :=\n  by decide +kernel\n\ntheorem retained_01211 : keepRoster (1,2,11) = true := by decide +kernel\n\ntheorem missing_fermat_rejected : checkWith candidateKey 2 = false := by decide +kernel\ntheorem missing_124_rejected :\n    checkWith (fun k => rosterKey k && !(decide (k = (1,2,4)))) 2 = false :=\n  by decide +kernel\n\nend StrongRudin.Search.ShortPlan\n\n#print axioms StrongRudin.Search.ShortPlan.key_roster_to_bit\n#print axioms StrongRudin.Search.ShortPlan.key_to_bit_of_sources\n#print axioms StrongRudin.Search.ShortPlan.fermat_provenance\n#print axioms StrongRudin.Search.ShortPlan.retained_01211\n#print axioms StrongRudin.Search.ShortPlan.missing_fermat_rejected\n#print axioms StrongRudin.Search.ShortPlan.missing_124_rejected\n"
print(lean.replace("@packed@",packet).replace("@clauses@","\n".join(defs)+"\n\n"+comb),end="")

