import Lean

namespace StrongRudin.ThirdEarlyRecords

/-- The numerator and denominator of the dimensionless third-multiple
slope, for a normalized quartet. The physical slope divides it by g. -/
def numerator (b c d : Nat) : Nat := 8*(d-b-c)*(d*d-(c-b)*(c-b))
def denominator (b c d : Nat) : Nat :=
    ((d-b-c:Nat)^2 - 4*b*c)^2 + (4*b*c-(d-b-c:Nat)^2)^2

def square (a : Int) : Bool :=
  decide (0≤a ∧ a.toNat=a.toNat.sqrt*a.toNat.sqrt)

def survey (M q b j : Nat) : List Nat :=
  (List.range (M+1)).filter fun n => square ((b:Int)+(q:Int)*((n:Int)-(j:Int)))

def primitiveSlope (N G : Nat) : Nat×Nat :=
  (N/Nat.gcd N G,G/Nat.gcd N G)

theorem primitive_recovered {q b N G : Nat} (hq : 0<q)
    (hN : 0<N) (prim : Nat.Coprime b q) (rel : b*N=q*G) :
    primitiveSlope N G=(q,b) := by
  have dv : q∣N := prim.symm.dvd_of_dvd_mul_left ⟨G,rel⟩
  obtain ⟨s,hs⟩ := dv
  have e : G=b*s := by
    apply Nat.mul_left_cancel hq
    rw [← rel,hs,Nat.mul_left_comm]
  rw [hs,e,primitiveSlope,Nat.gcd_mul_right,Nat.coprime_comm.mp prim,Nat.one_mul]
  have sg : 0<s := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h,Nat.mul_zero] at hs
    omega
  simp [Nat.mul_div_cancel _ sg]

abbrev Check (K M : Nat) : Prop :=
  ∀ d : Fin (M+1), ∀ b c : Fin (d.val+1), 0<b.val ∧ b.val<c.val ∧ c.val<d.val ∧ b.val+c.val≤d.val →
    ∀ g : Fin (M/d.val+1), 0<g.val →
      let N := numerator b.val c.val d.val
      let G := g.val*denominator b.val c.val d.val
      let P := primitiveSlope N G
      0<N → 0<P.1 → 8∣P.1 → P.1≠24 → square P.2 = true →
        ∀ j : Fin (M-g.val*d.val+1), (survey M P.1 P.2 j.val).length<K

def offsets (M q b : Nat) : List Nat :=
  (List.range (2*M+1)).filter fun t => square ((b:Int)+(q:Int)*((t:Int)-(M:Int)))

def window (M j : Nat) (xs : List Nat) : List Nat :=
  xs.filter fun t => decide (M-j≤t ∧ t≤2*M-j)

theorem exact_window {M q b j : Nat} (hj : j≤M) :
    (survey M q b j).length ≤ (window M j (offsets M q b)).length := by
  let f := fun n : Nat => M-j+n
  have hnd : ((survey M q b j).map f).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp (R := fun u v : Nat => u ≠ v)
    · intro u v h uv
      exact h (by dsimp [f] at uv; omega)
    · exact List.Nodup.sublist List.filter_sublist List.nodup_range
  have sub : (survey M q b j).map f ⊆ window M j (offsets M q b) := by
    intro t ht
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp ht
    have hn' := List.mem_filter.mp hn
    have l := List.mem_range.mp hn'.1
    apply List.mem_filter.mpr
    constructor
    · apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr (by dsimp [f]; omega),?_⟩
      have eq : ((f n:Int)-(M:Int)) = ((n:Int)-(j:Int)) := by dsimp [f]; omega
      rw [eq]
      exact hn'.2
    · exact decide_eq_true (by dsimp [f]; omega)
  simpa only [List.length_map] using hnd.length_le_of_subset sub

def scanD (K M d : Nat) : Bool :=
  (List.range (d+1)).all fun b =>
    (List.range (d+1)).all fun c =>
      if 0<b ∧ b<c ∧ c<d ∧ b+c≤d then
        (List.range (M/d+1)).all fun g =>
          let N := numerator b c d
          let G := g*denominator b c d
          let P := primitiveSlope N G
          if 0<g ∧ 0<N ∧ 0<P.1 ∧ 8∣P.1 ∧ P.1≠24 ∧ square P.2=true then
            let O := offsets M P.1 P.2
            O.length<K || (List.range (M-g*d+1)).all fun j =>
              decide ((window M j O).length<K)
          else true
      else true

theorem scan_sound {K M : Nat}
    (h : ∀ d : Fin (M+1), scanD K M d.val = true) : Check K M := by
  intro d b c shape g gp N G P hn hp eight ne sq j
  have D := h d
  unfold scanD at D
  have B := List.all_eq_true.mp D _ (List.mem_range.mpr b.isLt)
  have C := List.all_eq_true.mp B _ (List.mem_range.mpr c.isLt)
  rw [if_pos shape] at C
  have G0 := List.all_eq_true.mp C _ (List.mem_range.mpr g.isLt)
  change (if 0<g.val ∧ 0<N ∧ 0<P.1 ∧ 8∣P.1 ∧ P.1≠24 ∧ square P.2=true then _ else _) = true at G0
  rw [if_pos ⟨gp,hn,hp,eight,ne,sq⟩] at G0
  apply Nat.lt_of_le_of_lt (exact_window (show j.val≤M from by have := j.isLt; omega))
  rcases Bool.or_eq_true_iff.mp G0 with H|H
  · exact Nat.lt_of_le_of_lt List.filter_sublist.length_le (of_decide_eq_true H)
  · exact of_decide_eq_true (List.all_eq_true.mp H _ (List.mem_range.mpr j.isLt))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem exact_early_records : Check 5 7 ∧ Check 6 12 ∧ Check 7 15 ∧ Check 8 22 := by
  refine ⟨scan_sound ?_,scan_sound ?_,scan_sound ?_,scan_sound ?_⟩ <;> decide +kernel

theorem early_third {K M q b w v d g j : Nat} (ranges :
    (K=5 ∧ M=7) ∨ (K=6 ∧ M=12) ∨ (K=7 ∧ M=15) ∨ (K=8 ∧ M=22))
    (shape : 0<w ∧ w<v ∧ v<d ∧ w+v≤d)
    (ng : 0<g) (fits : j+g*d≤M)
    (hq : 0<q) (eight : 8∣q) (different : q≠24) (qb : Nat.Coprime b q)
    (hN : 0<numerator w v d)
    (rel : b*numerator w v d=q*(g*denominator w v d)) (sq : square b=true) :
    (survey M q b j).length<K := by
  have bound : d≤M := by
    have h := Nat.le_mul_of_pos_left d ng
    omega
  have dl : g≤M/d := (Nat.le_div_iff_mul_le (by omega : 0<d)).2 (by omega)
  have cases : Check K M := by
    rcases ranges with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact exact_early_records.1
    · exact exact_early_records.2.1
    · exact exact_early_records.2.2.1
    · exact exact_early_records.2.2.2
  have effective := primitive_recovered hq hN qb rel
  let I : Fin (M+1) := ⟨d,by omega⟩
  let W : Fin (I.val+1) := ⟨w,by change w<d+1; omega⟩
  let V : Fin (I.val+1) := ⟨v,by change v<d+1; omega⟩
  let G : Fin (M/I.val+1) := ⟨g,by change g<M/d+1; omega⟩
  have T := cases I W V shape G ng
  dsimp only [I,W,V,G,Fin.val_mk] at T
  rw [effective] at T
  exact T hN hq eight different sq ⟨j,by omega⟩

end StrongRudin.ThirdEarlyRecords


