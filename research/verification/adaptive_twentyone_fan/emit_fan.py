print("import Std\nimport StrongRudin.Search\nnamespace StrongRudin.Search\nnamespace ForwardDegree\ndef one (v : Nat) : Bool := (v &&& (v-1)) == 0\n\ntheorem one_sound {v a b : Nat} (ab : a<b)\n    (p : v.testBit a = true) (q : v.testBit b = true)\n    (ok : one v = true) : False := by\n  have nz : v≠0 := by intro e; simp [e] at p\n  obtain ⟨j,e⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo nz).mp (eq_of_beq ok)\n  simp only [e,Nat.testBit_two_pow,decide_eq_true_eq] at p q\n  omega\n\ndef through (k : Nat) := 2^(k+1)-1\ndef mask (row : Rows) (a b c : Nat) := (row (b-a) (c-a)) <<< a\ndef seed (r : Rows) (a b c d : Nat) :=\n  mask r a b c &&& mask r a b d &&& mask r a c d &&& mask r b c d\ndef nbr (r : Rows) (a b c d x : Nat) :=\n  mask r a b x &&& mask r a c x &&& mask r a d x &&&\n  mask r b c x &&& mask r b d x &&& mask r c d x\ndef joint (r : Rows) (a b c d x y : Nat) :=\n  mask r a x y &&& mask r b x y &&& mask r c x y &&& mask r d x y\ndef above (v x : Nat) := v ^^^ (v &&& through x)\n\ndef fan {α : Type} (f : Nat → α → Bool) : List (Nat × α) → Nat → Bool\n  | [], v => v == 0\n  | (i,w)::rest, v => f i w && fan f rest (v ^^^ 2^i)\n\ntheorem fan_ok {α : Type} {f : Nat → α → Bool} {xs : List (Nat × α)} {v i : Nat}\n    (live : v.testBit i = true) (pass : fan f xs v = true) : ∃ w, f i w = true := by\n  induction xs generalizing v with\n  | nil =>\n    have hv : v=0 := by simpa [fan] using pass\n    simp [hv] at live\n  | cons head rest ih =>\n    rcases head with ⟨k,w⟩\n    simp only [fan,Bool.and_eq_true] at pass\n    by_cases e : k=i\n    · subst k\n      exact ⟨w,pass.1⟩\n    · exact ih (v:=v ^^^ 2^k) (by simp [live,e]) pass.2\n\nabbrev Plan := List (Nat × List (Nat × List (Nat × Unit)))\n\ndef pass (plan : Plan) (r : Rows) (a b c d s : Nat) : Bool :=\n  let V := above (seed r a b c d &&& through (8*s)) d\n  fan (fun x ys =>\n    let U := above (V &&& nbr r a b c d x) x\n    fan (fun y zs =>\n      let M := above (U &&& nbr r a b c d y &&& joint r a b c d x y) y\n      fan (fun z _ => one (above (M &&& nbr r a b c d z &&& mask r x y z) z))\n        zs (M &&& through (6*s))) ys (U &&& through (5*s)))\n    plan (V &&& through (4*s))\n\nprivate theorem mem {r : Rows} {a b c z : Nat} (az : a<z) (hit : ok r a b c z=true) :\n    (mask r a b c).testBit z=true := by\n  simp [mask,Nat.testBit_shiftLeft,show z≥a by omega,show (r (b-a) (c-a)).testBit (z-a)=true from hit]\n\nprivate theorem top {v x i : Nat} (h : v.testBit i = true) (g : x<i) :\n    (above v x).testBit i = true := by\n  simp [above,through,h,show ¬i<x+1 by omega]\n\nprivate theorem limit {v x i : Nat} (h : v.testBit i = true) (g : i≤x) :\n    (v &&& through x).testBit i = true := by\n  simp [through,h,show i<x+1 by omega]\ntheorem pass_sound {plan : Plan} {r : Rows} {s : Nat} (m : Nat → Nat)\n    (inc : ∀ i j, i<j → j≤8 → m i<m j)\n    (bd : ∀ i, i≤8 → m i≤i*s)\n    (safe : ∀ i j k l, i<j → j<k → k<l → l≤8 → ok r (m i) (m j) (m k) (m l) = true)\n    (yes : pass plan r (m 0) (m 1) (m 2) (m 3) s = true) : False := by\n  have M (i j k l : Nat) (ij : i<j) (jk : j<k) (kl : k<l) (hl : l≤8) :=\n    mem (inc i l (by omega) hl) (safe i j k l ij jk kl hl)\n  let V := above (seed r (m 0) (m 1) (m 2) (m 3) &&& through (8*s)) (m 3)\n  have vm (i : Nat) (lo : 3<i) (hi : i≤8) : V.testBit (m i) = true := by\n    apply top _ (inc 3 i lo hi)\n    apply limit _ (Nat.le_trans (bd i hi) (Nat.mul_le_mul_right _ hi))\n    simp only [seed,Nat.testBit_and,Bool.and_eq_true]\n    exact ⟨⟨⟨M 0 1 2 i (by decide) (by decide) (by omega) hi,\n      M 0 1 3 i (by decide) (by decide) lo hi⟩,\n      M 0 2 3 i (by decide) (by decide) lo hi⟩,\n      M 1 2 3 i (by decide) (by decide) lo hi⟩\n  let N := fun j => nbr r (m 0) (m 1) (m 2) (m 3) (m j)\n  have edge (j i : Nat) (jlo : 3<j) (ji : j<i) (hi : i≤8) : (N j).testBit (m i)=true := by\n    simp only [N,nbr,Nat.testBit_and,Bool.and_eq_true]\n    exact ⟨⟨⟨⟨⟨M 0 1 j i (by decide) (by omega) ji hi,\n      M 0 2 j i (by decide) (by omega) ji hi⟩,\n      M 0 3 j i (by decide) jlo ji hi⟩,\n      M 1 2 j i (by decide) (by omega) ji hi⟩,\n      M 1 3 j i (by decide) jlo ji hi⟩,\n      M 2 3 j i (by decide) jlo ji hi⟩\n  let U := above (V &&& N 4) (m 4)\n  have um (i : Nat) (lo : 4<i) (hi : i≤8) : U.testBit (m i)=true := by\n    apply top _ (inc 4 i lo hi)\n    simp only [Nat.testBit_and,vm i (by omega) hi,edge 4 i (by decide) lo hi,Bool.and_self]\n  let J := joint r (m 0) (m 1) (m 2) (m 3) (m 4) (m 5)\n  let A := above (U &&& N 5 &&& J) (m 5)\n  have am (i : Nat) (lo : 5<i) (hi : i≤8) : A.testBit (m i)=true := by\n    apply top _ (inc 5 i lo hi)\n    simp only [Nat.testBit_and,Bool.and_eq_true,J,joint]\n    exact ⟨⟨um i (by omega) hi,edge 5 i (by decide) lo hi⟩,\n      ⟨⟨⟨M 0 4 5 i (by decide) (by decide) lo hi,\n          M 1 4 5 i (by decide) (by decide) lo hi⟩,\n          M 2 4 5 i (by decide) (by decide) lo hi⟩,\n          M 3 4 5 i (by decide) (by decide) lo hi⟩⟩\n  have nm (i : Nat) (lo : 6<i) (hi : i≤8) :\n      (above (A &&& N 6 &&& mask r (m 4) (m 5) (m 6)) (m 6)).testBit (m i)=true := by\n    apply top _ (inc 6 i lo hi)\n    simp only [Nat.testBit_and,am i (by omega) hi,edge 6 i (by decide) lo hi,M 4 5 6 i (by decide) (by decide) lo hi,Bool.and_self]\n  unfold pass at yes\n  obtain ⟨ys,cx⟩ := fan_ok (limit (vm 4 (by decide) (by decide)) (bd 4 (by decide))) yes\n  obtain ⟨zs,cy⟩ := fan_ok (limit (um 5 (by decide) (by decide)) (bd 5 (by decide))) cx\n  obtain ⟨_,cz⟩ := fan_ok (limit (am 6 (by decide) (by decide)) (bd 6 (by decide))) cy\n  exact one_sound (inc 7 8 (by decide) (by decide))\n    (nm 7 (by decide) (by decide)) (nm 8 (by decide) (by decide)) cz\n#print axioms pass_sound\n")
import json
rows,summary=json.load(open('thin9.json'))
# index by (c,b), and use a dedicated empty default case
D=sorted((b*1024+c,t) for b,c,t in rows)
D.append((1024**2,0))
def tree(i,j):
    if i==j:
        k,v=D[i];return f'(if n == {k} then {hex(v)} else 0)'
    h=(i+j)//2
    rhs=f'(if Nat.ble n {D[h][0]} then {tree(i,h)} else {tree(h+1,j)})'
    if 5<=j-i<=10:
        print(f"def chunk{i} (n : Nat) : Nat := "+rhs)
        return f"(chunk{i} n)"
    return rhs
print("set_option maxRecDepth 30000\nset_option maxHeartbeats 20000000")
print("def sparse (n : Nat) : Nat := "+tree(0,len(D)-1))
print("def table (b c : Nat) := (2^2021-1) ^^^ sparse (1024*b+c)")
import math,json,itertools as it
raw,stats=json.load(open('thin9.json'))
rows={(b,c):t for b,c,t in raw}
P=[0,101,102,303];h=4
def key(b,c,d):
    if b+c>d:b,c=d-c,d-b
    g=math.gcd(b,c,d)
    return b//g,c//g,d//g
def cutshape(row):
    S=set()
    for (b,c),t in row.items():
        while t:
            w=t&-t; t-=w; S.add(key(b,c,w.bit_length()-1))
    return S
def makeplan(r,ell=8):
    hi=(1<<(101*ell+1))-1
    def layer(T,j,v):
        for a,b in it.combinations(T,2):
            v &= ~(r.get((b-a,j-a),0)<<a)
        return v&(-2<<j)
    def enum(v,k):
        v=v&((1<<(101*k+1))-1)
        while v:
            w=v&-v;v-=w;yield w.bit_length()-1
    V=hi&(-2<<P[-1])
    for a,b,c in it.combinations(P,3):
        V &= ~(r.get((b-a,c-a),0)<<a)

    out=[]
    for x in enum(V,4):
        U=layer(P,x,V)
        ys=[]
        for y in enum(U,5):
            M=layer(P+[x],y,U)
            zs=["("+str(z)+",())" for z in enum(M,6)]
            ys.append("("+str(y)+",["+",".join(zs)+"])")
        out.append("("+str(x)+",["+",".join(ys)+"])")
    return "["+",".join(out)+"]"
print('def plan : Plan := '+makeplan(rows))
print("theorem checked : pass plan table 0 101 102 303 101 = true := by decide +kernel")
print("#print axioms checked")
print("def ex8 (i : Nat) : Nat :=\n  match i with\n  | 0 => 0 | 1 => 101 | 2 => 102 | 3 => 303\n  | 4 => 329 | 5 => 330 | 6 => 522 | _ => 586\n\ntheorem control :\n    (∀ i : Fin 8, ex8 i.val ≤ 101*i.val) ∧\n    (∀ i j : Fin 8, i.val<j.val → ex8 i.val < ex8 j.val) ∧\n    (∀ i j k l : Fin 8, i.val<j.val → j.val<k.val → k.val<l.val →\n       ok table (ex8 i.val) (ex8 j.val) (ex8 k.val) (ex8 l.val) = true) := by decide +kernel\n#print axioms control\ntheorem no_nine {r : Rows}\n    (supports : ∀ a b c d, a<b → b<c → c<d → d≤808 →\n      ok r a b c d = true → ok table a b c d = true)\n    (m : Nat → Nat)\n    (pre : m 0=0 ∧ m 1=101 ∧ m 2=102 ∧ m 3=303)\n    (inc : ∀ i j, i<j → j≤8 → m i<m j)\n    (bd : ∀ i, i≤8 → m i≤101*i)\n    (good : ∀ i j k l, i<j → j<k → k<l → l≤8 → ok r (m i) (m j) (m k) (m l) = true) :\n    False := by\n  apply pass_sound (plan:=plan) (r:=table) (s:=101) m inc\n  · intro i hi\n    rw [Nat.mul_comm]\n    exact bd i hi\n  · intro i j k l ij jk kl hl\n    exact supports _ _ _ _ (inc i j ij (by omega)) (inc j k jk (by omega)) (inc k l kl hl)\n      (by have := bd l hl; omega) (good i j k l ij jk kl hl)\n  · rw [pre.1,pre.2.1,pre.2.2.1,pre.2.2.2]\n    exact checked\n#print axioms no_nine\nend ForwardDegree\nend StrongRudin.Search\n")
