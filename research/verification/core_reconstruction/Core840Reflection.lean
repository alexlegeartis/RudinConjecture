import CoreSingletonJoin

namespace StrongRudin.Recorded1578.Affine
open StrongRudin.Recorded1578
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 14000
set_option exponentiation.threshold 20000

private theorem sr {p a : Nat} : Same p a a := rfl

private theorem sm {p a b x y : Nat} (h : Same p a b) (k : Same p x y) :
    Same p (a*x) (b*y) := by
  unfold Same at *
  rw [Nat.mul_mod a x,Nat.mul_mod b y,h,k]

private theorem sa {p a b x y : Nat} (h : Same p a b) (k : Same p x y) :
    Same p (a+x) (b+y) := by
  unfold Same at *
  rw [Nat.add_mod a x,Nat.add_mod b y,h,k]

/-- Modular-only interface to the already-authenticated singleton row.
The same two signs and the zero class are kept. No new prime masks
are computed here. -/
theorem residue_ratio_of_singleton {p r A q : Nat} {xs : List Nat}
    (cert : singletonCertificate p r xs=true)
    (qz : q%p≠0) (roots : ∀ i∈xs, SquareMod p (A+q*i)) :
    (840*A)%p=(961*q)%p := by
  have data : smallPrimeCheck p=true ∧ r<p ∧ 840*r%p=961%p ∧
      (overlaps p (squareMask p) xs ||| overlaps p (otherMask p (squareMask p)) xs)=
        (1 <<< r) := by
    simpa only [singletonCertificate,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] using cert
  obtain ⟨prime,_,sighting,single⟩ := data
  have pp := greaterThanOne prime
  have pos : 0<p := by omega
  obtain ⟨u,ui⟩ := exists_inverse_nat pp (primeCheck_coprime prime qz)
  let x := (A*u)%p
  have xlt : x<p := Nat.mod_lt _ pos
  have ui' : Same p (q*u) 1 := by
    unfold Same
    rw [ui,Nat.mod_eq_of_lt pp]
  have xeq : Same p x (A*u) := Nat.mod_mod _ _
  have xnorm : Same p (q*x) A := by
    have t := sm (p:=p) (a:=q) sr xeq
    rw [show q*(A*u)=A*(q*u) by ac_rfl] at t
    exact t.trans (by simpa only [Same,Nat.mul_one] using sm (sr (a:=A)) ui')
  have eq_at (i : Nat) : Same p (q*((x+i)%p)) (A+q*i) :=
    (sm (sr (a:=q)) (Nat.mod_mod (x+i) p)).trans
      (by simpa only [Same,Nat.mul_add] using sa xnorm (sr (a:=q*i)))
  have sq_at (i : Nat) (hi : i∈xs) : SquareMod p (q*((x+i)%p)) := by
    obtain ⟨z,hz⟩ := roots i hi
    refine ⟨z,?_⟩
    exact hz.trans (eq_at i).symm
  have includes :
      (overlaps p (squareMask p) xs ||| overlaps p (otherMask p (squareMask p)) xs).testBit x=true := by
    rw [Nat.testBit_or,Bool.or_eq_true]
    by_cases squ : SquareMod p q
    · left
      rw [overlap_correct xlt]
      intro i hi
      exact (squareMask_correct pos (Nat.mod_lt _ pos)).mpr
        (cancel_square prime qz squ (sq_at i hi))
    · right
      rw [overlap_correct xlt]
      intro i hi
      apply (other_correct pos (Nat.mod_lt _ pos)).mpr
      by_cases z : (x+i)%p=0
      · exact Or.inl z
      · right
        intro hh
        apply squ
        have nz : ((x+i)%p)%p≠0 := by rw [Nat.mod_mod]; exact z
        have s := sq_at i hi
        rw [Nat.mul_comm q] at s
        exact cancel_square prime nz hh s
  rw [single,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at includes
  have hlook : Same p (840*x) 961 := by rw [← includes]; exact sighting
  have hdiff : (840*A)%p=(961*q)%p := by
    have h₁ := sm (p:=p) (a:=840) sr xnorm
    have h₂ := sm (y:=q) hlook sr
    exact h₁.symm.trans (by
      simpa only [Same,show 840*(q*x)=(840*x)*q by ac_rfl] using h₂)
  exact hdiff

def width : Nat := 1797

theorem core_le_width {i : Nat} (hi : i∈coreOffsets) : i≤width :=
  of_decide_eq_true (List.all_eq_true.mp (by decide +kernel :
    coreOffsets.all (fun i => decide (i≤width))=true) i hi)

/-- A backward copy of the fixed core sees negative slope at its high
anchor. The proof uses a positive representative t of -q mod p, without
assuming that the reflected geometric data have step q. -/
private theorem reflected_prime_cut {p r B q : Nat}
    (cert : singletonCertificate p r coreOffsets = true)
    (hits : ∀ i∈coreOffsets, ∃ z : Nat, z*z=B+q*(width-i)) :
    p ∣ q*(840*(B+q*width)+961*q) := by
  by_cases qz : q%p=0
  · exact Nat.dvd_trans (Nat.dvd_of_mod_eq_zero qz) (Nat.dvd_mul_right _ _)
  have prime : smallPrimeCheck p=true :=
    (Bool.and_eq_true_iff.mp cert).1
  have ppos : 0<p := by have := greaterThanOne prime; omega
  let t := p-(q%p)
  have qrless : q%p<p := Nat.mod_lt _ ppos
  have hqt : q+t=p*(q/p+1) := by
    have h := Nat.mod_add_div q p
    unfold t
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have tnz : t%p≠0 := by
    intro z
    have h : (q+t)%p=0 := by rw [hqt,Nat.mul_mod_right]
    rw [Nat.add_mod q t,z,Nat.add_zero,Nat.mod_mod] at h
    exact qz h
  let H := B+q*width
  have hres (i : Nat) (hi : i∈coreOffsets) : SquareMod p (H+t*i) := by
    obtain ⟨z,hz⟩ := hits i hi
    refine ⟨z,?_⟩
    have hsplit : q*width=q*(width-i)+q*i := by
      rw [← Nat.mul_add,Nat.sub_add_cancel (core_le_width hi)]
    have hadd : q*i+t*i=p*((q/p+1)*i) := by
      rw [← Nat.add_mul,hqt,Nat.mul_assoc]
    have e : H+t*i=(B+q*(width-i))+p*((q/p+1)*i) := by
      unfold H
      omega
    unfold Same
    rw [hz,e,Nat.add_mul_mod_self_left]
  have hr := residue_ratio_of_singleton cert tnz hres
  have h0 : (840*H+961*q)%p=0 := by
    calc
      (840*H+961*q)%p = (961*t+961*q)%p := sa hr (sr (a:=961*q))
      _ = 0 := by
        rw [← Nat.mul_add,Nat.add_comm t q,hqt,
          show 961*(p*(q/p+1))=p*(961*(q/p+1)) by ac_rfl,Nat.mul_mod_right]
  exact Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h0) (Nat.dvd_mul_left _ q)

/-- The reflected copy is impossible on a positive step within the cap.
No primitive-anchor or record-span assumption is used here. -/
theorem reflected_core_impossible {B q : Nat}
    (q0 : 0<q) (qcap : q≤2^4000)
    (hits : ∀ i∈coreOffsets, ∃ z : Nat,z*z=B+q*(width-i)) : False := by
  let H := B+q*width
  obtain ⟨u,hu'⟩ := hits 0 (by decide)
  obtain ⟨v,hv'⟩ := hits 37 (by decide)
  have hu : u*u=H := by simpa only [H,Nat.sub_zero] using hu'
  have hv : v*v+37*q=H := by
    rw [hv']
    change B+q*1760+37*q=B+q*1797
    omega
  have hlt : v<u := Nat.lt_of_not_ge (fun h => by
    have m := Nat.mul_le_mul h h
    omega)
  have uBd : u≤37*q := by
    obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hlt)
    have wp : 0<w := by omega
    have he : u*u=v*v+w*(u+v) := by
      rw [hw]
      simp only [Nat.mul_add,Nat.add_mul]
      rw [Nat.mul_comm v w]
      ac_rfl
    have wle := Nat.mul_le_mul_right (u+v) (show 1≤w by omega)
    simp only [Nat.one_mul] at wle
    omega
  have sqBd : H≤(37*q)*(37*q) := hu ▸ Nat.mul_le_mul uBd uBd
  have hleft : 840*H≤1149960*(q*q) := by
    calc
      840*H ≤ 840*((37*q)*(37*q)) := Nat.mul_le_mul_left _ sqBd
      _ = 1149960*(q*q) := by
        change 840*((37*q)*(37*q))=(840*37*37)*(q*q)
        ac_rfl
  have qsq : q≤q*q := by simpa using Nat.mul_le_mul_left q (show 1≤q by omega)
  have hright := Nat.mul_le_mul_left 961 qsq
  have hsum : 840*H+961*q < 2^21*(q*q) := by
    have a : 840*H+961*q≤1150921*(q*q) := by omega
    exact Nat.lt_of_le_of_lt a
      (Nat.mul_lt_mul_of_pos_right (by decide) (Nat.mul_pos q0 q0))
  have hb : q*(840*H+961*q)<2^12021 := by
    calc
      q*(840*H+961*q) < q*(2^21*(q*q)) := Nat.mul_lt_mul_of_pos_left hsum q0
      _ ≤ 2^4000*(2^21*(2^4000*2^4000)) :=
        Nat.mul_le_mul qcap (Nat.mul_le_mul_left _ (Nat.mul_le_mul qcap qcap))
      _ = 2^12021 := by rw [← Nat.pow_add,← Nat.pow_add,← Nat.pow_add]
  have all : ∀ p∈physicalPrimes, p∣q*(840*H+961*q) := by
    intro p pm
    obtain ⟨r,hr,ep⟩ := List.mem_map.mp pm
    rcases r with ⟨p',r⟩
    change p'=p at ep
    subst p'
    exact reflected_prime_cut (List.all_eq_true.mp all_core_singletons (p,r) hr) hits
  have dvdP : physicalPrimes.prod ∣ q*(840*H+961*q) := by
    simpa using checkedChain_dvd actualPrimeChain (Nat.one_dvd _) all
  have pos : 0<q*(840*H+961*q) := Nat.mul_pos q0 (by omega)
  have k := Nat.le_of_dvd pos dvdP
  have p := actualPrimeProduct
  omega

end StrongRudin.Recorded1578.Affine

#print axioms StrongRudin.Recorded1578.Affine.residue_ratio_of_singleton
#print axioms StrongRudin.Recorded1578.Affine.reflected_core_impossible
