import StrongRudin.Pilot0124SignedSieve
import StrongRudin.Pilot0124HeightCap

namespace StrongRudin.Quartet.Pilot0124.SignedSieve

def PairCong (p : Int) (a b : Pair) : Prop := a.1%p=b.1%p ∧ a.2%p=b.2%p

private theorem mulCompat {p a b c d : Int} (h : a%p=b%p) (g : c%p=d%p) :
    (a*c)%p=(b*d)%p := by
  rw [Int.mul_emod a c,Int.mul_emod b d,h,g]

private theorem addCompat {p a b c d : Int} (h : a%p=b%p) (g : c%p=d%p) :
    (a+c)%p=(b+d)%p := by
  rw [Int.add_emod a c,Int.add_emod b d,h,g]

private theorem subCompat {p a b c d : Int} (h : a%p=b%p) (g : c%p=d%p) :
    (a-c)%p=(b-d)%p := by
  rw [Int.sub_emod a c,Int.sub_emod b d,h,g]

private theorem sqCompat {p a b : Int} (h : a%p=b%p) : a^2%p=b^2%p := by
  simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]
  exact mulCompat h h

private theorem next_compat (p : Int) {a b : Array Pair} (m : Nat)
    (h0 : PairCong p (entry a (m/2)) (entry b (m/2)))
    (h1 : PairCong p (entry a (m/2+1)) (entry b (m/2+1))) :
    PairCong p (next p a m) (next 0 b m) := by
  simp only [next]
  generalize e0 : entry a (m/2) = az at h0 ⊢
  generalize e1 : entry a (m/2+1) = av at h1 ⊢
  generalize f0 : entry b (m/2) = bz at h0 ⊢
  generalize f1 : entry b (m/2+1) = bv at h1 ⊢
  rcases az with ⟨x,z⟩
  rcases av with ⟨u,v⟩
  rcases bz with ⟨X,Z⟩
  rcases bv with ⟨U,V⟩
  dsimp only at h0 h1 ⊢
  unfold PairCong at h0 h1 ⊢
  split <;> simp only [Int.emod_emod,Int.emod_zero]
  · exact ⟨sqCompat (subCompat (mulCompat h0.1 h0.1)
      (mulCompat (mulCompat rfl h0.2) h0.2)),
      mulCompat (mulCompat (mulCompat (mulCompat rfl h0.1) h0.2)
        (addCompat h0.1 (mulCompat rfl h0.2)))
        (addCompat h0.1 (mulCompat rfl h0.2))⟩
  · exact ⟨sqCompat (subCompat (mulCompat h0.1 h1.1)
      (mulCompat (mulCompat rfl h0.2) h1.2)),
      mulCompat rfl (sqCompat (subCompat (mulCompat h0.1 h1.2) (mulCompat h1.1 h0.2)))⟩

private theorem trace_size (p : Int) (n : Nat) : (trace p n).size=n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [trace,Array.size_push,ih]

theorem trace_congr (p : Int) (n i : Nat) :
    PairCong p (entry (trace p n) i) (entry (trace 0 n) i) := by
  induction n generalizing i with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have s₁ := trace_size p n
    have s₂ := trace_size 0 n
    simp only [trace,entry,Array.getD_eq_getD_getElem?,Array.getElem?_push,
      s₁,s₂]
    split
    · simp only [Option.getD]
      exact next_compat p _ (ih _) (ih _)
    · simpa only [entry,Array.getD_eq_getD_getElem?] using ih i

/-- All five remaining positions are excluded if the actual curve point
has an odd multiplier 3..107 with the quotient-free signed abscissa. -/
theorem record_no_fifth_of_exact_trace (m : Fin 53) (i : Fin 5)
    {A q r s b c : Int} (A0 : A≠0)
    (anchor : A=r*r) (hit : A+q*(extra i)=s*s) (bezout : b*A+c*q=1)
    (slope : let t := entry (trace 0 106) (2*m.val+3)
      ; A*(t.1-2*t.2)=(8*t.2)*q) : False :=
  record_no_fifth_if_bounded_mul m i A0 anchor hit bezout slope
    (fun p _ => trace_congr p 106 (2*m.val+3))

end StrongRudin.Quartet.Pilot0124.SignedSieve

#print axioms StrongRudin.Quartet.Pilot0124.SignedSieve.trace_congr
#print axioms StrongRudin.Quartet.Pilot0124.SignedSieve.record_no_fifth_of_exact_trace

namespace StrongRudin.Quartet.Pilot0124.SignedSieve

/-- After the geometric height estimate and the actual multiplier
identity are supplied, nothing is left to calculate in the sieve. -/
theorem record_no_fifth_of_height_bound (m : Nat) (i : Fin 5)
    {A q r s b c mh : Int}
    (lo : 3≤m) (odd : m%2=1) (cap : mh≤8100)
    (law : (m:Int)^2*(3*60-45)≤64*(3*mh+16))
    (A0 : A≠0) (anchor : A=r*r) (hit : A+q*(extra i)=s*s)
    (bezout : b*A+c*q=1)
    (slope : let t := entry (trace 0 106) m
      ; A*(t.1-2*t.2)=(8*t.2)*q) : False := by
  have hi := HeightCap.multiplier_le_107 m mh cap odd law
  let k : Fin 53 := ⟨(m-3)/2, by omega⟩
  have formula : 2*k.val+3=m := by dsimp [k]; omega
  apply record_no_fifth_of_exact_trace k i A0 anchor hit bezout
  rwa [formula]

end StrongRudin.Quartet.Pilot0124.SignedSieve

#print axioms StrongRudin.Quartet.Pilot0124.SignedSieve.record_no_fifth_of_height_bound
