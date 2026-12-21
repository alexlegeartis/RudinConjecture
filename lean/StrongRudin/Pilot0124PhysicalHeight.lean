import StrongRudin.Pilot0124HeightCap
import StrongRudin.Pilot0124TraceCompat

set_option exponentiation.threshold 9000

namespace StrongRudin.Quartet.Pilot0124.HeightCap

/-- The signed abscissa [2A+8q:A] of the pilot has at most 8100
binary height bits in reduced coordinates. The first two square
hits alone bound A, so no tighter height conjecture is needed here. -/
theorem physical_cap {r s q : Int} (hr : 0≤r) (hs : 0≤s)
    (q0 : q≠0) (pair : s*s=r*r+q) (qcap : q.natAbs ≤ 2^4000) :
    bitFloor (reduce (2*(r*r)+8*q,r*r))≤8100 := by
  have f : q=(s-r)*(s+r) := by grind
  have nz : s-r≠0 := by
    intro h
    rw [h,Int.zero_mul] at f
    exact q0 f
  have one : 1≤(s-r).natAbs := Int.natAbs_pos.mpr nz
  have norm : q.natAbs=(s-r).natAbs*(s+r).natAbs := by rw [f,Int.natAbs_mul]
  have rb : r.natAbs≤(s+r).natAbs := by
    have p := Int.natAbs_of_nonneg hr
    have z := Int.natAbs_of_nonneg (show 0≤s+r by omega)
    omega
  have sumBound : (s+r).natAbs≤q.natAbs := by
    rw [norm]
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (s+r).natAbs one
  have ah : (r*r).natAbs ≤ 2^8000 := by
    have z := Nat.le_trans rb (Nat.le_trans sumBound qcap)
    rw [Int.natAbs_mul,show (8000:Nat)=4000+4000 by decide,Nat.pow_add]
    exact Nat.mul_le_mul z z
  let x := 2*(r*r)+8*q
  let a := r*r
  have xb : x.natAbs ≤ 2*(2^8000)+8*(2^4000) := by
    unfold x
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    rw [Int.natAbs_mul (2:Int),Int.natAbs_mul (8:Int)]
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 ah) (Nat.mul_le_mul_left 8 qcap)
  have bound : max x.natAbs a.natAbs < 2^8101 := by
    have xlt : x.natAbs < 2^8101 := Nat.lt_of_le_of_lt xb (by decide +kernel)
    have alt : a.natAbs < 2^8101 := Nat.lt_of_le_of_lt ah (by decide +kernel)
    rw [Nat.max_def]
    split <;> assumption
  unfold bitFloor reduce
  change (max (x / (Int.gcd x a : Int)).natAbs (a / (Int.gcd x a : Int)).natAbs).log2≤8100
  rw [Int.natAbs_ediv_of_dvd (Int.gcd_dvd_left x a),
    Int.natAbs_ediv_of_dvd (Int.gcd_dvd_right x a)]
  let z := max (x.natAbs / (Int.gcd x a : Int).natAbs) (a.natAbs / (Int.gcd x a : Int).natAbs)
  change z.log2≤8100
  have mono : z≤max x.natAbs a.natAbs := by
    have xle := Nat.le_trans (Nat.div_le_self x.natAbs (Int.gcd x a : Int).natAbs) (Nat.le_max_left x.natAbs a.natAbs)
    have ale := Nat.le_trans (Nat.div_le_self a.natAbs (Int.gcd x a : Int).natAbs) (Nat.le_max_right x.natAbs a.natAbs)
    unfold z
    rw [Nat.max_def]
    split <;> assumption
  by_cases h : z=0
  · simp [h]
  · have l := (Nat.log2_lt h).2 (Nat.lt_of_le_of_lt mono bound)
    omega

end StrongRudin.Quartet.Pilot0124.HeightCap

#print axioms StrongRudin.Quartet.Pilot0124.HeightCap.physical_cap

namespace StrongRudin.Quartet.Pilot0124.SignedSieve

/-- The first two square hits and the ambient bound on q supply the
height cap. Remaining premises identify the actual point with the
odd-multiple trace and give the geometric height inequality. -/
theorem record_no_fifth_of_physical_cap (m : Nat) (i : Fin 5)
    {r s t q b c : Int} (hr : 0<r) (hs : 0≤s) (q0 : q≠0)
    (pair : s*s=r*r+q) (qcap : q.natAbs≤2^4000)
    (lo : 3≤m) (odd : m%2=1)
    (law : (m:Int)^2*(3*60-45)≤64*(3*(HeightCap.bitFloor
      (HeightCap.reduce (2*(r*r)+8*q,r*r)):Int)+16))
    (hit : r*r+q*(extra i)=t*t) (bezout : b*(r*r)+c*q=1)
    (slope : let u := entry (trace 0 106) m
      ; (r*r)*(u.1-2*u.2)=(8*u.2)*q) : False := by
  have cap : (HeightCap.bitFloor (HeightCap.reduce (2*(r*r)+8*q,r*r)):Int)≤8100 := by
    have h := HeightCap.physical_cap (Int.le_of_lt hr) hs q0 pair qcap
    omega
  apply record_no_fifth_of_height_bound m i lo odd cap law (Int.ne_of_gt (Int.mul_pos hr hr)) rfl hit bezout slope

end StrongRudin.Quartet.Pilot0124.SignedSieve

#print axioms StrongRudin.Quartet.Pilot0124.SignedSieve.record_no_fifth_of_physical_cap
