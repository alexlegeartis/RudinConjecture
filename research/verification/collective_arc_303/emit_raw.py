import json
_,_,raw=json.load(open("plan.json"))
r={(b,c):v for b,c,v in raw}
assert len(r)==1500
print("import CollectiveArc\nnamespace StrongRudin.Search.CollectiveArc\nnamespace Raw")
print("set_option maxRecDepth 30000\nset_option maxHeartbeats 40000000")
def balanced(s):
    if len(s)==1:return s[0]
    k=len(s)//2
    return f"({balanced(s[:k])} ||| {balanced(s[k:])})"
bs=sorted({b for b,c in r})
for b in bs:
    words=[]
    for c,v in sorted((c,t) for (a,c),t in r.items() if b==a):
        assert (v>>c)<<c==v and v.bit_length()<=809
        words.append(f"(({hex(v>>c)}:Nat) <<< {1024*c})")
    print(f'def block{b} : Nat := '+balanced(words))
def group(bs):
    if len(bs)==1:return f"(if n == {bs[0]} then block{bs[0]} else 0)"
    k=len(bs)//2
    return f"(if Nat.ble n {bs[k-1]} then {group(bs[:k])} else {group(bs[k:])})"
print('def observed (n : Nat) : Nat := '+group(bs))
print("\ndef transcript := unroll observed\n\ntheorem subset_raw : ∀ b : Fin 809, (observed b.val &&& blocks b.val) = blocks b.val := by\n  decide +kernel\n#print axioms subset_raw\n\ntheorem transfer (a b c d : Nat) (ab : a<b) (bc : b<c) (cd : c<d)\n    (hi : d≤808) (h : ok transcript a b c d=true) : ok table a b c d=true := by\n  have lt : d-a<1024 := by omega\n  have lo : d-a≥c-a := by omega\n  simp only [ok,transcript,table,unroll,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,\n    decide_eq_true lt,Nat.testBit_shiftLeft,decide_eq_true lo,Bool.true_and,\n    Nat.testBit_shiftRight] at h ⊢\n  let idx := 1024*(c-a)+(d-a-(c-a))\n  have src : (observed (b-a)).testBit idx=false := by simpa [idx] using h\n  have e := congrArg (fun v : Nat => v.testBit idx) (subset_raw ⟨b-a,by omega⟩)\n  simp only [Nat.testBit_and,src,Bool.false_and] at e\n  have e' : (blocks (b-a)).testBit idx=false := e.symm\n  simpa [idx] using e'\n\ntheorem no_twenty_one_raw\n    (m : Nat → Nat)\n    (pre : m 0=0 ∧ m 1=101 ∧ m 2=102 ∧ m 3=303)\n    (inc : ∀ i j, i<j → j≤20 → m i<m j)\n    (bd : ∀ i, i≤20 → m i≤101*i)\n    (good : ∀ i j k l, i<j → j<k → k<l → l≤8 →\n      ok transcript (m i) (m j) (m k) (m l) = true) :\n    False := no_twenty_one transfer m pre inc bd good\n#print axioms no_twenty_one_raw\nend Raw\nend StrongRudin.Search.CollectiveArc\n")
