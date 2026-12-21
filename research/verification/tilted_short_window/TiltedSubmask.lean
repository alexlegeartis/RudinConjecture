import StrongRudin.TiltedShortWindow

/-! Conservative ingress for the opt-in stride-nine short windows.
Only the ordered bit addresses the selected walk can request matter. -/
namespace StrongRudin.Tilted
open Search

/-- Direction is intentional: a bit permitted by the source must
remain permitted by the tilted table, not conversely. -/
def Submask (cut : Nat) (source tilted : Rows) : Prop :=
  ∀ b c d, 0 < b → b < c → c < d → d ≤ cut →
    (source b c).testBit d = true → (tilted b c).testBit d = true

/-- Only d in (c, cut] is tested. This is not a whole-row equality. -/
def activeBits (cut c : Nat) : Nat := 2^(cut+1)-2^(c+1)

def verifySubmask (cut : Nat) (source tilted : Rows) : Bool :=
  (List.range (cut+1)).all fun c =>
    (List.range c).all fun b =>
      if 0 < b then
        let v := source b c &&& activeBits cut c
        decide ((v &&& tilted b c) = v)
      else true

private theorem activeBits_spec {cut c : Nat} (hc : c≤cut) (d : Nat) :
    (activeBits cut c).testBit d = (decide (d ≤ cut) && decide (c < d)) := by
  have le : 2^(c+1) ≤ 2^(cut+1) := Nat.pow_le_pow_of_le (by decide) (by omega)
  have hp := Nat.two_pow_pos (c+1)
  unfold activeBits
  rw [show 2^(cut+1)-2^(c+1) = 2^(cut+1)-((2^(c+1)-1)+1) by omega,
    Nat.testBit_two_pow_sub_succ (by omega),Nat.testBit_two_pow_sub_one]
  by_cases hd : d≤cut <;> by_cases hcd : c<d <;>
    simp [hd,hcd,show d<cut+1 ↔ d≤cut by omega, show d<c+1 ↔ ¬ c<d by omega]

private theorem activeBits_live {cut c d : Nat} (hcd : c < d) (hd : d ≤ cut) :
    (activeBits cut c).testBit d = true := by
  rw [activeBits_spec (by omega)]
  simp [hd,hcd]

theorem submask_of_verified {cut : Nat} {source tilted : Rows}
    (h : verifySubmask cut source tilted = true) : Submask cut source tilted := by
  intro b c d hb hbc hcd hd src
  unfold verifySubmask at h
  have hc := List.all_eq_true.mp h c (List.mem_range.mpr (by omega))
  have hb' := List.all_eq_true.mp hc b (List.mem_range.mpr hbc)
  rw [if_pos hb] at hb'
  have e := congrArg (fun m : Nat => m.testBit d) (of_decide_eq_true hb')
  simp only [Nat.testBit_and, src, activeBits_live hcd hd, Bool.true_and] at e
  exact e


/-- The executable check inspects exactly the indicated ordered bits. -/
theorem verifySubmask_iff {cut : Nat} {source tilted : Rows} :
    verifySubmask cut source tilted = true ↔ Submask cut source tilted := by
  refine ⟨submask_of_verified,?_⟩
  intro h
  apply List.all_eq_true.mpr
  intro c hc
  have hc' : c≤cut := Nat.le_of_lt_succ (List.mem_range.mp hc)
  apply List.all_eq_true.mpr
  intro b hb
  by_cases bp : 0<b
  · rw [if_pos bp]
    apply decide_eq_true
    apply Nat.eq_of_testBit_eq
    intro d
    rw [Nat.testBit_and,Nat.testBit_and,activeBits_spec hc']
    cases sourceBit : (source b c).testBit d
    · simp
    · by_cases hd : d≤cut
      · by_cases cd : c<d
        · simp [hd,cd,h _ _ _ bp (List.mem_range.mp hb) cd hd sourceBit]
        · simp [hd,cd]
      · simp [hd]
  · simp [bp]

/-- A source table may be specified by a normalized shape oracle.
The source-row relation is itself an explicit input. -/
def SourceKeyReads (cut : Nat) (source : Rows) (keep : Shape → Bool) : Prop :=
  ∀ b c d, 0 < b → b < c → c < d → d ≤ cut →
    (source b c).testBit d = keep (key b c d)


/-- The relaxed shape policy used by the stride-nine packed generator:
unexamined keys and known realizable (1,2,11) are kept. -/
def keepTilted (keep : Shape → Bool) (k : Shape) : Bool :=
  decide (13 < k.1 ∨ k = (1,2,11)) || keep k

/-- If both packed layouts have their stated canonical-key semantics,
conservativity also follows symbolically from the relaxed policy.
This does not certify the packed decoders or any excluded source bit. -/
theorem submask_of_relaxed_key_layout {cut : Nat} {source tilted : Rows} {keep : Shape → Bool}
    (src : SourceKeyReads cut source keep)
    (dst : SourceKeyReads cut tilted (keepTilted keep)) : Submask cut source tilted := by
  intro b c d hb bc cd hd live
  have hk := src b c d hb bc cd hd
  rw [hk] at live
  rw [dst b c d hb bc cd hd]
  simp [keepTilted,live]

private theorem rebase_diff {base i : Nat} (lo : base ≤ i) (j : Nat) :
    (j-base)-(i-base) = j-i := by omega

theorem ok_rebase (row : Rows) {base i : Nat} (lo : base ≤ i) (j k l : Nat) :
    ok row (i-base) (j-base) (k-base) (l-base) = ok row i j k l := by
  simp only [ok,rebase_diff lo]

theorem key_rebase {base i : Nat} (lo : base ≤ i) (j k l : Nat) :
    key ((j-base)-(i-base)) ((k-base)-(i-base)) ((l-base)-(i-base)) =
      key (j-i) (k-i) (l-i) := by
  simp only [rebase_diff lo]

/-- The normalized key is formed from offsets from the first physical
quartet hit, even when the surrounding nine-hit block begins earlier. -/
theorem accept_key_of_submask {cut : Nat} {source tilted : Rows} {keep : Shape → Bool}
    (rows : Submask cut source tilted) (read : SourceKeyReads cut source keep)
    {base i j k l : Nat} (base_le : base ≤ i)
    (ij : i<j) (jk : j<k) (kl : k<l) (fits : l-i ≤ cut)
    (yes : lookup keep i j k l = true) :
    ok tilted (i-base) (j-base) (k-base) (l-base) = true := by
  rw [ok_rebase tilted base_le]
  apply rows _ _ _ (by omega) (by omega) (by omega) fits
  rw [read _ _ _ (by omega) (by omega) (by omega) fits]
  exact yes

private theorem le_hit {n : Nat → Nat} {K i j : Nat}
    (inc : ∀ i j, i<j → j<K → n i<n j) (ij : i≤j) (hj : j<K) : n i≤n j := by
  by_cases h : i=j
  · rw [h]
    exact Nat.le_refl _
  · exact Nat.le_of_lt (inc i j (by omega) hj)

private theorem cap63 {r : Nat} (lo : 4 ≤ r) (hi : r ≤ 7) : cap r ≤ 63 := by
  unfold cap
  split <;> omega

/-- Preserve the original physical arithmetic progression under a
change of origin. This applies at every genuine endpoint. -/
theorem centered_term (q A : Int) {o p : Nat} (le : o ≤ p) :
    (A+q*(o:Int)) + q*((p-o:Nat):Int) = A+q*(p:Int) := by
  rw [Int.ofNat_sub le,Int.mul_sub]
  omega

theorem physical_gcd (q A : Int) (p : Nat) :
    Int.gcd (A+q*(p:Int)) q = Int.gcd A q :=
  Int.gcd_add_mul_left_left q A p

def rooted (y : Int) : Prop := ∃ z : Int, z^2 = y

/-- The actual endpoint, after centering; all three fields concern the
same physical term, not the normalized shape index. -/
structure PhysicalAnchor (allow : Int → Int → Bool) (q y : Int) : Prop where
  primitive : Int.gcd y q = 1
  root : rooted y
  gate : allow q y = true

def nineOffsets (n : Nat → Nat) (o i : Nat) : Nat := n (o+i)-n o

/-- The nine-hit witness required by the source arithmetic, without
asserting any truth of its excluded rows. -/
structure NineWitness (q A : Int) (x : Nat → Nat) : Prop where
  zero : x 0 = 0
  inc : ∀ i j, i<j → j≤8 → x i<x j
  within : ∀ i≤8, x i≤96
  physicalCeil : x 8 ≤ 96
  primitive : Int.gcd A q = 1
  square : ∀ i≤8, rooted (A+q*(x i:Int))

/-- One common source-table arithmetic contract. The witness can be
converted to the local count in Arithmetic 8 12 by the existing
finite cardinality bridge; that arithmetic is not assumed true here. -/
def NineAccept (source : Rows) (allow : Int → Int → Bool) : Prop :=
  ∀ (q A : Int) (x : Nat → Nat), 0 < q → 8 ∣ q → q ≠ 24 → q ≤ 2^4000 →
    NineWitness q A x →
    ∀ i j k l, i<j → j<k → k<l → l≤8 →
      PhysicalAnchor allow q (A+q*(x i:Int)) →
      PhysicalAnchor allow q (A+q*(x l:Int)) →
      ok source (x i) (x j) (x k) (x l) = true

/-- Keep the original small-record arithmetic separate from the
surrounding nine-hit route. -/
def RecordAccept (source : Rows) (K : Nat) (n : Nat → Nat) : Prop :=
  K≤12 → ∀ i j k l, i<j → j<k → k<l → l<K →
    ok source (n i) (n j) (n k) (n l) = true

theorem nineWitness_of_surround {K o : Nat} {n : Nat → Nat} {q A : Int}
    (inc : ∀ i j, i<j → j<K → n i<n j)
    (ofit : o+8<K) (osmall : n (o+8)≤n o+96)
    (cop : Int.gcd A q = 1) (hit : ∀ i<K, rooted (A+q*(n i:Int))) :
    NineWitness q (A+q*(n o:Int)) (nineOffsets n o) := by
  have less (i : Nat) (hi : i≤8) : n o ≤ n (o+i) :=
    le_hit inc (by omega) (by omega)
  have upper (i : Nat) (hi : i≤8) : nineOffsets n o i≤96 := by
    have htop : n (o+i) ≤ n (o+8) := le_hit inc (by omega) ofit
    unfold nineOffsets
    omega
  refine ⟨by simp [nineOffsets], ?_, upper, upper 8 (by decide), ?_, ?_⟩
  · intro i j ij hj
    have hlt := inc (o+i) (o+j) (by omega) (by omega)
    have h0 := less i (by omega)
    unfold nineOffsets
    omega
  · rw [physical_gcd q A (n o),cop]
  · intro i hi
    unfold nineOffsets
    rw [centered_term q A (less i hi)]
    exact hit (o+i) (by omega)

/-- The endpoint guard and gcd are invariant under the shift to the
surrounding block. This theorem never applies a guard to a shape label. -/
theorem nineAnchor_of_physical {K o i : Nat} {n : Nat → Nat} {q A : Int}
    {allow : Int → Int → Bool}
    (inc : ∀ i j, i<j → j<K → n i<n j)
    (ofit : o+8<K) (hi : i≤8)
    (cop : Int.gcd A q = 1) (hit : ∀ j<K, rooted (A+q*(n j:Int)))
    (guard : ∀ j<K, allow q (A+q*(n j:Int)) = true) :
    PhysicalAnchor allow q ((A+q*(n o:Int))+q*(nineOffsets n o i:Int)) := by
  have ij : o+i<K := by omega
  have lt : n o ≤ n (o+i) := le_hit inc (by omega) ij
  unfold nineOffsets
  rw [centered_term q A lt]
  exact ⟨(physical_gcd q A _).trans cop, hit _ ij, guard _ ij⟩

/-- The existing Surround theorem supplies all indexing. Remaining
arithmetic assumptions are precisely the original record arithmetic,
the source nine-hit arithmetic, and validity of the physical anchors.
The final bit comparison is away from arithmetic (only d≤63). -/
theorem safe_of_surround_submask {source tilted : Rows} {K : Nat} {n : Nat → Nat}
    {q A : Int} {allow : Int → Int → Bool}
    (sub : Submask 63 source tilted)
    (inc : ∀ i j, i<j → j<K → n i<n j)
    (qpos : 0 < q) (eight : 8 ∣ q) (neq : q ≠ 24) (qcap : q ≤ 2^4000)
    (cop : Int.gcd A q = 1) (hit : ∀ i<K, rooted (A+q*(n i:Int)))
    (guard : ∀ i<K, allow q (A+q*(n i:Int)) = true)
    (recordSafe : RecordAccept source K n) (nineSafe : NineAccept source allow) :
    Safe tilted K n := by
  intro a r hr hR fit span sur i j k l ij jk kl hl
  have hlK : a+l<K := by omega
  have fstB : n a≤n (a+i) := le_hit inc (by omega) (by omega)
  have lstB : n (a+l)≤n (a+r) := le_hit inc (by omega) fit
  have ab : n (a+i)<n (a+j) := inc _ _ (by omega) (by omega)
  have bc : n (a+j)<n (a+k) := inc _ _ (by omega) (by omega)
  have cd : n (a+k)<n (a+l) := inc _ _ (by omega) hlK
  have capB := cap63 hr hR
  have dist : n (a+l)-n (a+i)≤63 := by omega
  apply sub _ _ _ (by omega) (by omega) (by omega) dist
  rcases sur with small | ⟨o,ofit,osmall,oa,ro⟩
  · exact recordSafe small _ _ _ _ (by omega) (by omega) (by omega) hlK
  · let I := a+i-o
    let J := a+j-o
    let L := a+k-o
    let T := a+l-o
    have hi' : o+I=a+i := by dsimp [I]; omega
    have hj' : o+J=a+j := by dsimp [J]; omega
    have hk' : o+L=a+k := by dsimp [L]; omega
    have hl' : o+T=a+l := by dsimp [T]; omega
    have iJ : I<J := by dsimp [I,J]; omega
    have jL : J<L := by dsimp [J,L]; omega
    have lT : L<T := by dsimp [L,T]; omega
    have T8 : T≤8 := by dsimp [T]; omega
    have nine := nineWitness_of_surround inc ofit osmall cop hit
    have left := nineAnchor_of_physical inc ofit (i := I) (by omega) cop hit guard
    have right := nineAnchor_of_physical inc ofit T8 cop hit guard
    have answer := nineSafe q (A+q*(n o:Int)) (nineOffsets n o) qpos eight neq qcap
      nine I J L T iJ jL lT T8 left right
    unfold nineOffsets at answer
    rw [hi',hj',hk',hl',ok_rebase source (le_hit inc (by omega) (by omega))] at answer
    exact answer

/-- Host the exact numerical stride-nine packed table without rerunning
its checked walks. Its concrete bit comparison is separately supplied. -/
theorem sixtyThree_safe_of_verified {source : Rows} {K : Nat} {n : Nat → Nat}
    {q A : Int} {allow : Int → Int → Bool}
    (sub : verifySubmask 63 source Search.SixtyThree.row = true)
    (inc : ∀ i j, i<j → j<K → n i<n j)
    (qpos : 0 < q) (eight : 8 ∣ q) (neq : q ≠ 24) (qcap : q ≤ 2^4000)
    (cop : Int.gcd A q = 1) (hit : ∀ i<K, rooted (A+q*(n i:Int)))
    (guard : ∀ i<K, allow q (A+q*(n i:Int)) = true)
    (recordSafe : RecordAccept source K n) (nineSafe : NineAccept source allow) :
    Safe Search.SixtyThree.row K n :=
  safe_of_surround_submask (submask_of_verified sub) inc qpos eight neq qcap cop hit guard
    recordSafe nineSafe

end StrongRudin.Tilted

#print axioms StrongRudin.Tilted.submask_of_verified
#print axioms StrongRudin.Tilted.verifySubmask_iff
#print axioms StrongRudin.Tilted.submask_of_relaxed_key_layout
#print axioms StrongRudin.Tilted.accept_key_of_submask
#print axioms StrongRudin.Tilted.nineWitness_of_surround
#print axioms StrongRudin.Tilted.nineAnchor_of_physical
#print axioms StrongRudin.Tilted.safe_of_surround_submask
#print axioms StrongRudin.Tilted.sixtyThree_safe_of_verified
