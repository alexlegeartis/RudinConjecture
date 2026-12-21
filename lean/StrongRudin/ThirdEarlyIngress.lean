import StrongRudin.ThirdEarlyRecords
import StrongRudin.QuartetThirdSlope
import StrongRudin.ShapeLift

/-! Apply the finite early record survey to distinct genuine roots.
Positive normalized slope selects the physical left anchor: a reflected
third multiple is already impossible before enumeration. -/
namespace StrongRudin.ThirdEarlyRecords

private theorem sqrt_mul_self (n : Nat) : (n*n).sqrt = n := by
  have lower := Nat.sqrt_le (n*n)
  have upper := Nat.lt_succ_sqrt (n*n)
  have mulStrict {a b : Nat} (h : a<b) : a*a < b*b := by
    simpa only [Nat.pow_two] using Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro h
    exact (Nat.not_le_of_gt (mulStrict h)) lower
  · apply Nat.le_of_not_gt
    intro h
    have hs : (n*n).sqrt+1 ≤ n := h
    exact (Nat.not_le_of_gt upper) (Nat.mul_le_mul hs hs)

theorem square_of_int_root {y r : Int} (h : r^2 = y) : square y = true := by
  have hy : 0 ≤ y := h ▸ Int.sq_nonneg r
  have e : ((r.natAbs*r.natAbs:Nat):Int) = y := by
    have eq : ((r.natAbs*r.natAbs:Nat):Int) = (r.natAbs:Int)^2 := by
      rw [Int.natCast_mul]
      grind
    exact eq.trans ((Int.natAbs_pow_two r).trans h)
  unfold square
  apply decide_eq_true
  refine ⟨hy, ?_⟩
  rw [← e]
  change r.natAbs*r.natAbs = (r.natAbs*r.natAbs).sqrt * (r.natAbs*r.natAbs).sqrt
  rw [sqrt_mul_self]

/-- A list of K distinct physical hits in [0,M]; it need not contain
all squares in the interval. Root witnesses may be signed. -/
structure RootWitnesses (K M q : Nat) (a : Int) where
  pos : Fin K → Nat
  root : Fin K → Int
  injective : ∀ i j, pos i = pos j → i = j
  bounded : ∀ i, pos i ≤ M
  hit : ∀ i, (root i)^2 = a+(q:Int)*(pos i:Int)

/-- The survey is centered at the physical anchor j, but positions
are not translated twice. Each of the K physical hits contributes a
different member of the survey. -/
theorem RootWitnesses.length_le_survey {K M q : Nat} {a : Int}
    (R : RootWitnesses K M q a) (j : Nat) (hA : 0 ≤ a+(q:Int)*j) :
    K ≤ (survey M q (a+(q:Int)*j).toNat j).length := by
  let xs := (List.finRange K).map R.pos
  have nd : xs.Nodup := by
    unfold xs List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp (R := fun u v : Fin K => u ≠ v)
    · intro u v h e
      exact h (R.injective u v e)
    · exact List.nodup_finRange K
  have sub : xs ⊆ survey M q (a+(q:Int)*j).toNat j := by
    intro n hn
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hn
    unfold survey
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (Nat.lt_succ_of_le (R.bounded i)), ?_⟩
    have term : (((a+(q:Int)*j).toNat:Nat):Int) +
        (q:Int)*((R.pos i:Int)-(j:Int)) = a+(q:Int)*(R.pos i:Int) := by
      rw [Int.toNat_of_nonneg hA,Int.mul_sub]
      omega
    rw [term]
    exact square_of_int_root (R.hit i)
  simpa only [xs,List.length_map,List.length_finRange] using nd.length_le_of_subset sub

/-- Positions in the normalized ordering. For negative orientation
the anchor is physically the rightmost endpoint, not an abstract
change of sign of q in the survey. -/
structure NormalizedAt {K : Nat} (pos : Fin K → Nat) where
  pivot : Fin K
  slotB : Fin K
  slotC : Fin K
  endpoint : Fin K
  b : Nat
  c : Nat
  d : Nat
  g : Nat
  e : Int
  shape : 0 < b ∧ b < c ∧ c < d ∧ b+c ≤ d
  scale : 0 < g
  sign : e = 1 ∨ e = -1
  slotB_eq : (pos slotB:Int) = (pos pivot:Int)+e*(g:Int)*(b:Int)
  slotC_eq : (pos slotC:Int) = (pos pivot:Int)+e*(g:Int)*(c:Int)
  endpoint_eq : (pos endpoint:Int) = (pos pivot:Int)+e*(g:Int)*(d:Int)


private theorem key_sum (B C D : Nat) (hB : B ≤ D) (hC : C ≤ D) :
    let k := Search.key B C D
    k.1+k.2.1 ≤ k.2.2 := by
  unfold Search.key
  by_cases h : B+C ≤ D
  · simp only [if_pos h]
    exact Nat.le_trans Nat.div_add_div_le_add_div (Nat.div_le_div_right h)
  · simp only [if_neg h]
    exact Nat.le_trans Nat.div_add_div_le_add_div
      (Nat.div_le_div_right (by omega : (D-C)+(D-B)≤D))

private theorem forward_coordinate {l r g d : Nat} (le : l≤r) (eq : r-l=g*d) :
    (r:Int) = (l:Int)+1*(g:Int)*(d:Int) := by
  have hn : r=l+g*d := by omega
  simpa only [Int.natCast_add,Int.natCast_mul,Int.one_mul]
    using congrArg (fun n : Nat => (n:Int)) hn

private theorem backward_coordinate {l r g d : Nat} (le : l≤r) (eq : r-l=g*d) :
    (l:Int) = (r:Int)+(-1)*(g:Int)*(d:Int) := by
  have he := forward_coordinate le eq
  rw [Int.one_mul] at he
  grind

/-- The project's canonical search key is attached to a genuine
ordered quartet. A reflected key uses the physical right endpoint
as pivot and reverses the two interior witnesses. -/
theorem normalizedAt_of_four {K : Nat} {pos : Fin K → Nat} (i₀ i₁ i₂ i₃ : Fin K)
    (h₀ : pos i₀ < pos i₁) (h₁ : pos i₁ < pos i₂) (h₂ : pos i₂ < pos i₃) :
    ∃ P : NormalizedAt pos,
      (P.b,P.c,P.d) = Search.key (pos i₁-pos i₀) (pos i₂-pos i₀) (pos i₃-pos i₀) ∧
      ((P.e=1 ∧ P.pivot=i₀) ∨ (P.e= -1 ∧ P.pivot=i₃)) := by
  let B := pos i₁-pos i₀
  let C := pos i₂-pos i₀
  let D := pos i₃-pos i₀
  have bpos : 0 < B := by dsimp [B]; omega
  have bc : B < C := by dsimp [B,C]; omega
  have cd : C < D := by dsimp [C,D]; omega
  have dpos : 0 < D := by omega
  obtain ⟨g,hg,rep⟩ := Search.key_lift (by omega : B≤D) (by omega : C≤D) dpos
  have sum := key_sum B C D (by omega) (by omega)
  rcases hkey : Search.key B C D with ⟨b,c,d⟩
  rw [hkey] at rep sum
  change b+c ≤ d at sum
  rcases rep with ⟨hb,hc,hd⟩ | ⟨hb,hc,hd⟩
  · have bp : 0 < b := by
      apply Nat.pos_of_ne_zero
      intro e
      rw [e,Nat.mul_zero] at hb
      omega
    have bc' : b < c := Nat.lt_of_mul_lt_mul_left (by rwa [← hb, ← hc])
    have cd' : c < d := Nat.lt_of_mul_lt_mul_left (by rwa [← hc, ← hd])
    refine ⟨⟨i₀,i₁,i₂,i₃,b,c,d,g,1,⟨bp,bc',cd',sum⟩,hg,Or.inl rfl,?_,?_,?_⟩,
      ?_, Or.inl ⟨rfl,rfl⟩⟩
    · exact forward_coordinate (Nat.le_of_lt h₀) hb
    · exact forward_coordinate (by omega) hc
    · exact forward_coordinate (by omega) hd
    · rfl
  · have wc : 0 < d-c := by
      apply Nat.pos_of_ne_zero
      intro e
      rw [e,Nat.mul_zero] at hb
      omega
    have backStrict : d-c < d-b := Nat.lt_of_mul_lt_mul_left (by rwa [← hb, ← hc])
    have dStrict : d-b < d := Nat.lt_of_mul_lt_mul_left (by rwa [← hc, ← hd])
    have bp : 0 < b := by omega
    have bc' : b < c := by omega
    have cd' : c < d := by omega
    have diffB : pos i₃-pos i₂ = g*b := by
      have h : D-C = g*b := by rw [hd,hc,← Nat.mul_sub,Nat.sub_sub_self (by omega : b≤d)]
      dsimp [D,C] at h
      omega
    have diffC : pos i₃-pos i₁ = g*c := by
      have h : D-B = g*c := by rw [hd,hb,← Nat.mul_sub,Nat.sub_sub_self (by omega : c≤d)]
      dsimp [D,B] at h
      omega
    refine ⟨⟨i₃,i₂,i₁,i₀,b,c,d,g,-1,⟨bp,bc',cd',sum⟩,hg,Or.inr rfl,?_,?_,?_⟩,
      ?_, Or.inr ⟨rfl,rfl⟩⟩
    · exact backward_coordinate (Nat.le_of_lt h₂) diffB
    · exact backward_coordinate (by omega) diffC
    · exact backward_coordinate (by omega) hd
    · rfl

private theorem cast_numerator {b c d : Nat}
    (shape : b ≤ c ∧ c ≤ d ∧ b+c ≤ d) :
    (numerator b c d:Int) = StrongRudin.Quartet.ThirdSlope.num b c d := by
  have subq : (c-b)*(c-b) ≤ d*d :=
    Nat.mul_le_mul (by omega) (by omega)
  have shiftCast : ((d-b-c:Nat):Int) = (d:Int)-b-c := by
    rw [Int.ofNat_sub (by omega : c≤d-b), Int.ofNat_sub (by omega : b≤d)]
  unfold numerator StrongRudin.Quartet.ThirdSlope.num StrongRudin.Quartet.ThirdSlope.shift
  simp only [Int.natCast_mul]
  rw [shiftCast, Int.ofNat_sub subq, Int.natCast_mul, Int.natCast_mul,
    Int.ofNat_sub shape.1]
  grind

private theorem cast_squared_difference (x y : Nat) :
    ((((x-y)^2+(y-x)^2 : Nat)):Int) = ((x:Int)-y)^2 := by
  by_cases h : y≤x
  · have h₀ : y-x=0 := by omega
    simp [h₀,Int.ofNat_sub h]
  · have he : x≤y := by omega
    have h₀ : x-y=0 := by omega
    simp only [h₀,Int.natCast_add,Int.natCast_pow,Int.natCast_zero,
      Int.zero_pow (by decide : 2 ≠ 0),Int.zero_add,Int.ofNat_sub he]
    grind

private theorem cast_denominator {b c d : Nat}
    (shape : b+c ≤ d) :
    (denominator b c d:Int) = StrongRudin.Quartet.ThirdSlope.den b c d := by
  unfold denominator StrongRudin.Quartet.ThirdSlope.den StrongRudin.Quartet.ThirdSlope.shift
  rw [cast_squared_difference, Int.natCast_pow, Int.natCast_mul, Int.natCast_mul,
    Int.ofNat_sub (by omega : c ≤ d-b),Int.ofNat_sub (by omega : b ≤ d)]
  rfl

/-- Signed homogeneous evidence at a positive anchor yields exactly the
positive normalized slope required by the finite early survey. -/
theorem orient_homogeneous {A q b c d g : Nat} {e : Int}
    (hA : 0 < A) (hq : 0 < q) (hg : 0 < g) (sgn : e = 1 ∨ e = -1)
    (shape : 0 < b ∧ b < c ∧ c < d ∧ b+c ≤ d)
    (hom : let w := StrongRudin.Quartet.ThirdSlope.third (b:Int) (c:Int) (d:Int)
      (A:Int)*(w.1-(b:Int)*c*w.2) = ((b:Int)*c*d)*w.2*(e*(q:Int)*g)) :
    e = 1 ∧ 0 < numerator b c d ∧ A*numerator b c d = q*(g*denominator b c d) := by
  have sr := StrongRudin.Quartet.ThirdSlope.from_homogeneous
    (show 0 < (b:Int) by omega) (show 0 < (c:Int) by omega)
    (show 0 < (d:Int) by omega) hom
  rw [← cast_numerator ⟨by omega,by omega,shape.2.2.2⟩,
    ← cast_denominator shape.2.2.2] at sr
  have delta : 0 < d*d-(c-b)*(c-b) := by
    apply Nat.sub_pos_of_lt
    simpa only [Nat.pow_two] using
      Nat.pow_lt_pow_left (show c-b<d by omega) (by decide : 2≠0)
  have hN : 0 < numerator b c d := by
    by_cases hn : 0 < numerator b c d
    · exact hn
    have hz : numerator b c d = 0 := by omega
    have sh : d-b-c = 0 := by
      by_cases hp : 0 < d-b-c
      · have h := Nat.mul_pos (Nat.mul_pos (by decide : 0<8) hp) delta
        change 0 < numerator b c d at h
        omega
      · omega
    have denP : 0 < denominator b c d := by
      have hbc := Nat.mul_pos (Nat.mul_pos (show 0 < 4 by decide) shape.1)
        (show 0 < c by omega)
      unfold denominator
      simp [sh,Nat.pow_pos hbc]
    have en : e≠0 := by rcases sgn with rfl | rfl <;> decide
    have nz : e*(q:Int)*(g:Int)*(denominator b c d:Int) ≠ 0 :=
      Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero en (by omega)) (by omega)) (by omega)
    rw [hz,Int.natCast_zero,Int.mul_zero] at sr
    exact (nz sr.symm).elim
  rcases sgn with rfl | rfl
  · refine ⟨rfl,hN,Int.ofNat_inj.mp ?_⟩
    simp only [Int.natCast_mul, Int.one_mul] at sr ⊢
    exact sr.trans (by ac_rfl)
  · have lhs : 0 < (A:Int)*(numerator b c d:Int) := Int.mul_pos (by omega) (by omega)
    have rhs : 0 ≤ (q:Int)*(g:Int)*(denominator b c d:Int) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
    have opp : (-1:Int)*(q:Int)*(g:Int)*(denominator b c d:Int) =
        -((q:Int)*(g:Int)*(denominator b c d:Int)) := by grind
    rw [opp] at sr
    omega

/-- Early record exclusion from the same normalized positions and actual
roots. No table assumption other than the checked early survey. -/
theorem not_third_at_normalized_hits {K M q : Nat} {a : Int}
    (R : RootWitnesses K M q a) (P : NormalizedAt R.pos)
    (ranges : (K=5 ∧ M=7) ∨ (K=6 ∧ M=12) ∨ (K=7 ∧ M=15) ∨ (K=8 ∧ M=22))
    (hq : 0 < q) (eight : 8 ∣ q) (nonstandard : q ≠ 24) (prim : Int.gcd a (q:Int) = 1)
    (slope : let w := StrongRudin.Quartet.ThirdSlope.third (P.b:Int) (P.c:Int) (P.d:Int)
      (a+(q:Int)*(R.pos P.pivot:Int))*(w.1-(P.b:Int)*P.c*w.2) =
        ((P.b:Int)*P.c*P.d)*w.2*(P.e*(q:Int)*P.g)) : False := by
  let j := R.pos P.pivot
  let A : Int := a+(q:Int)*j
  have A_nonneg : 0 ≤ A := by
    change 0 ≤ a+(q:Int)*(R.pos P.pivot:Int)
    rw [← R.hit P.pivot]
    exact Int.sq_nonneg (R.root P.pivot)
  have gcdA : Int.gcd A (q:Int) = 1 := by
    dsimp only [A]
    rwa [Int.gcd_add_mul_left_left]
  have A_pos : 0 < A := by
    have qbig : 1 < q := by obtain ⟨k,hk⟩ := eight; omega
    by_cases hz : A=0
    · rw [hz,Int.gcd_zero_left] at gcdA
      change q = 1 at gcdA
      omega
    · omega
  let B := A.toNat
  have castB : (B:Int)=A := Int.toNat_of_nonneg A_nonneg
  have primB : Nat.Coprime B q := by
    rw [← castB,Int.gcd_natCast_natCast] at gcdA
    exact gcdA
  have actualSq : square B = true := by
    apply square_of_int_root (r := R.root P.pivot)
    exact (R.hit P.pivot).trans castB.symm
  have s :
      let w := StrongRudin.Quartet.ThirdSlope.third (P.b:Int) (P.c:Int) (P.d:Int)
      (B:Int)*(w.1-(P.b:Int)*P.c*w.2) =
        ((P.b:Int)*P.c*P.d)*w.2*(P.e*(q:Int)*P.g) := by
    rw [castB]
    exact slope
  obtain ⟨eOne,numPos,rel⟩ := orient_homogeneous (by omega : 0 < B) hq P.scale P.sign P.shape s
  have physical : R.pos P.endpoint = j+P.g*P.d := by
    apply Int.ofNat_inj.mp
    have h := P.endpoint_eq
    rw [eOne,Int.one_mul] at h
    simpa only [Int.natCast_add,Int.natCast_mul,j] using h
  have fits : j+P.g*P.d ≤ M := physical ▸ R.bounded P.endpoint
  have small := early_third ranges P.shape P.scale fits hq eight nonstandard primB numPos rel actualSq
  exact (Nat.not_le_of_gt small) (R.length_le_survey j A_nonneg)

end StrongRudin.ThirdEarlyRecords

