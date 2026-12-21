set_option autoImplicit false
namespace StrongRudin.Quartet.Pilot01211.Effective
theorem primitive_scale {A D b q g : Nat} (hD : 0<D) (hq : 0<q) (hg : 0<g)
    (red : Nat.Coprime D A) (primitive : Nat.Coprime b q)
    (rel : D*(q*g)=A*b) :
    ∃ s h : Nat, 0<s ∧ 0<h ∧ b=D*s ∧ g=s*h ∧ A=q*h := by
  have dvd : D ∣ A*b := ⟨q*g,rel.symm⟩
  obtain ⟨s,bs⟩ := red.dvd_of_dvd_mul_left dvd
  have eff : q*g=A*s := by
    apply Nat.mul_left_cancel hD
    calc
      D*(q*g) = A*b := rel
      _ = A*(D*s) := by rw [bs]
      _ = D*(A*s) := Nat.mul_left_comm _ _ _
  have hs : 0<s := by
    apply Nat.pos_of_ne_zero
    intro hz
    simp [hz] at eff
    exact (Nat.ne_of_gt (Nat.mul_pos hq hg)) eff
  have cb : s.Coprime q := (Nat.Coprime.coprime_dvd_left
    (show s ∣ b from ⟨D,by rw [bs,Nat.mul_comm]⟩) primitive)
  have ds : s ∣ q*g := ⟨A,by rw [eff,Nat.mul_comm]⟩
  obtain ⟨h,gh⟩ := cb.dvd_of_dvd_mul_left ds
  have hh : 0<h := by
    apply Nat.pos_of_ne_zero
    intro hz
    simp [hz] at gh
    exact (Nat.ne_of_gt hg) gh
  have heff : (q*h)*s=A*s := by
    rw [Nat.mul_assoc,Nat.mul_comm h s,← gh,eff]
  exact ⟨s,h,hs,hh,bs,gh,(Nat.mul_right_cancel hs heff).symm⟩

def sqNat (n : Nat) : Bool := n == n.sqrt*n.sqrt
def sq (n : Int) : Bool := decide (0≤n) && sqNat n.toNat
def tally (q d : Int) (x : Nat) : Nat :=
  ((List.range 97).filter (fun k => sq (d+q*(Int.ofNat k-Int.ofNat x)))).length

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem fifth_classify {b q g : Nat} (hq : 0<q) (hg : 0<g) (gm : g≤8)
    (h8 : q%8=0) (hb : sqNat b=true) (cop : Nat.Coprime b q)
    (rel : 954529*(q*g)=6868680*b) :
    b=954529 ∧ ((g=1 ∧ q=6868680) ∨ (g=3 ∧ q=2289560) ∨
      (g=5 ∧ q=1373736) ∨ (g=7 ∧ q=981240)) := by
  obtain ⟨s,h,hs,hh,bs,gh,hr⟩ := primitive_scale (by decide : 0<954529) hq hg
    (by decide : Nat.Coprime 954529 6868680) cop rel
  have sl : s≤8 := Nat.le_trans (gh ▸ Nat.le_mul_of_pos_right s hh : s≤g) gm
  have hl : h≤8 := Nat.le_trans (gh ▸ Nat.le_mul_of_pos_left h hs : h≤g) gm
  have qe : q=6868680/h := by rw [hr, Nat.mul_div_cancel _ hh]
  have tab : ∀ s h : Fin 9, 0<s.val → 0<h.val → s.val*h.val≤8 →
      (6868680/h.val)*h.val=6868680 →
      (6868680/h.val)%8=0 → sqNat (954529*s.val)=true →
      Nat.Coprime (954529*s.val) (6868680/h.val) →
      s.val=1 ∧ ((s.val*h.val=1 ∧ 6868680/h.val=6868680) ∨
        (s.val*h.val=3 ∧ 6868680/h.val=2289560) ∨
        (s.val*h.val=5 ∧ 6868680/h.val=1373736) ∨
        (s.val*h.val=7 ∧ 6868680/h.val=981240)) := by decide +kernel
  have ht := tab ⟨s,by omega⟩ ⟨h,by omega⟩ hs hh (show s*h≤8 from gh ▸ gm)
    (by rw [← qe,← hr]) (by rwa [← qe]) (by rwa [← bs]) (by rwa [← bs,← qe])
  change s=1 ∧ _ at ht
  rw [bs,ht.1]
  exact ⟨by decide, by simpa only [gh,qe] using ht.2⟩

def offsets (q : Int) : List Nat :=
  (List.range 193).filter (fun t => sq (954529+q*(Int.ofNat t-96)))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem fifth_offsets :
    offsets 6868680 = [96,97,98,107] ∧
    offsets 2289560 = [96,99,102,129] ∧
    offsets 1373736 = [96,101,106,151] ∧
    offsets 981240 = [96,103,110,154,173] := by decide +kernel

theorem fifth_g3_square_control :
    954529=977^2 ∧ 954529+2289560*3=2797^2 ∧
    954529+2289560*6=3833^2 ∧ 954529+2289560*33=8747^2 := by decide +kernel
#print axioms primitive_scale
#print axioms fifth_classify
#print axioms fifth_offsets
#print axioms fifth_g3_square_control
def dbl (a : Int × Int) : Int × Int :=
  ((a.1^2-180*a.2^2)^2, 4*a.1*a.2*(a.1+9*a.2)*(a.1+20*a.2))
def adjacent (a c : Int × Int) : Int × Int :=
  ((a.1*c.1-180*a.2*c.2)^2, 2*(a.1*c.2-c.1*a.2)^2)
def m5 : Int × Int :=
  let a := ((2: Int), (1: Int))
  let b := dbl a
  adjacent b (adjacent a b)
theorem m5_slope : 0<m5.2 ∧
    954529*(m5.1-2*m5.2)=22*6868680*m5.2 := by decide +kernel
#print axioms m5_slope
theorem hit_to_offset {q : Int} {x k : Nat} (hx : x≤96) (hk : k≤96) :
    (sq (954529+q*(Int.ofNat k-Int.ofNat x))=true →
      96+k-x ∈ offsets q) ∧
    (sq (954529-q*(Int.ofNat k-Int.ofNat x))=true →
      96+x-k ∈ offsets q) := by
  constructor
  · intro h
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (by omega),?_⟩
    have H : (Int.ofNat (96+k-x))-96 = (Int.ofNat k)-(Int.ofNat x) := by simp only [Int.ofNat_eq_natCast]; omega
    exact H ▸ h
  · intro h
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (by omega),?_⟩
    have H : (Int.ofNat (96+x-k))-96 = -((Int.ofNat k)-(Int.ofNat x)) := by simp only [Int.ofNat_eq_natCast]; omega
    rw [H,Int.mul_neg,← Int.sub_eq_add_neg]
    exact h

theorem offset_injective {x k l : Nat} (hx : x≤96) (hk : k≤96) (hl : l≤96) :
    (96+k-x=96+l-x → k=l) ∧ (96+x-k=96+x-l → k=l) := by omega
#print axioms hit_to_offset
#print axioms offset_injective
end StrongRudin.Quartet.Pilot01211.Effective
