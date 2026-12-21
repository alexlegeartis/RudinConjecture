import Lean

namespace StrongRudin.TripleRootBound

private theorem mul_le_mul_nn {a b c d : Int} (hab : a≤b) (hcd : c≤d)
    (hc : 0≤c) (hb : 0≤b) : a*c≤b*d :=
  Int.le_trans (Int.mul_le_mul_of_nonneg_right hab hc)
    (Int.mul_le_mul_of_nonneg_left hcd hb)

/-- Clear denominators in the three-root alignment bound.
The squared gap is at most q*M/N, where q=4Q; the divisibility input
is the signed-divisor bound on the three pair gaps. -/
theorem aligned_three_integer {Q D u v M N : Int}
    (hQ : 0<Q) (hu : 0<u) (hv : 0<v)
    (hN : 0<N)
    (dvd : (8*Q*D^2) ∣ u*v*(u+v))
    (span : N*(u+v)^2 ≤ 4*Q*M) :
    16*N^3*D^4 ≤ M^3*Q := by
  let S := u+v
  let B := 32*Q*D^2
  have hp : 0<u*v*S := Int.mul_pos (Int.mul_pos hu hv) (by dsimp [S]; omega)
  have dv : 8*Q*D^2≤u*v*S := Int.le_of_dvd hp dvd
  have nn : 0≤(u-v)^2*S :=
    Int.mul_nonneg (Int.sq_nonneg _) (by dsimp [S]; omega)
  have id : (u-v)^2*S = S^3 - 4*(u*v*S) := by dsimp [S]; grind
  have gain : B≤S^3 := by
    rw [id] at nn
    have rest : 4*(u*v*S)≤S^3 := by omega
    calc
      B = 4*(8*Q*D^2) := by dsimp [B]; grind
      _ ≤ 4*(u*v*S) := Int.mul_le_mul_of_nonneg_left dv (by decide)
      _ ≤ S^3 := rest
  have hB : 0≤B := by
    dsimp [B]
    exact Int.mul_nonneg (Int.mul_nonneg (by decide) (by omega)) (Int.sq_nonneg _)
  have sQ : 0≤S^3 := Int.le_trans hB gain
  have g2 : B^2≤S^6 := by
    have e := mul_le_mul_nn gain gain hB sQ
    rw [← show B^2=B*B by grind,←show S^6=S^3*S^3 by grind] at e
    exact e
  let U := N*S^2
  let W := 4*Q*M
  have hU : 0≤U := Int.mul_nonneg (by omega) (Int.sq_nonneg _)
  have hW : 0≤W := Int.le_trans hU span
  have q2 := mul_le_mul_nn span span hU hW
  have q3 := mul_le_mul_nn q2 span hU (Int.mul_nonneg hW hW)
  have hN3 : 0≤N^3 := by
    rw [show N^3=N^2*N by grind]
    exact Int.mul_nonneg (Int.sq_nonneg _) (by omega)
  have left := Int.mul_le_mul_of_nonneg_left g2 hN3
  have c3 : N^3*S^6 ≤ (4*Q*M)^3 := by
    rw [show N^3*S^6=(N*S^2)*(N*S^2)*(N*S^2) by grind,
      show (4*Q*M)^3=(4*Q*M)*(4*Q*M)*(4*Q*M) by grind]
    exact q3
  have result := Int.le_trans left c3
  have H : 0<64*(Q^2) := by
    rw [show Q^2=Q*Q by grind]
    exact Int.mul_pos (by decide) (Int.mul_pos hQ hQ)
  apply Int.le_of_mul_le_mul_left _ H
  rw [show (64*Q^2)*(16*N^3*D^4)=N^3*B^2 by dsimp [B]; grind,
    show (64*Q^2)*(M^3*Q)=(4*Q*M)^3 by grind]
  exact result

theorem bound_span25 {Q D u v : Int}
    (hQ : 0<Q) (hu : 0<u) (hv : 0<v)
    (dvd : (8*Q*D^2) ∣ u*v*(u+v))
    (span : (u+v)^2 ≤ 100*Q) : D^4 < 977*Q := by
  have span' : (1:Int)*(u+v)^2 ≤ 4*Q*25 := by rw [Int.one_mul]; omega
  have h := aligned_three_integer hQ hu hv (by decide) dvd span'
  change 16*D^4 ≤ 15625*Q at h
  omega

theorem bound_span27 {Q D u v : Int}
    (hQ : 0<Q) (hu : 0<u) (hv : 0<v)
    (dvd : (8*Q*D^2) ∣ u*v*(u+v))
    (span : (u+v)^2 ≤ 108*Q) : D^4 < 1231*Q := by
  have span' : (1:Int)*(u+v)^2 ≤ 4*Q*27 := by rw [Int.one_mul]; omega
  have h := aligned_three_integer hQ hu hv (by decide) dvd span'
  change 16*D^4 ≤ 19683*Q at h
  omega

theorem bound_span98 {Q D u v : Int}
    (hQ : 0<Q) (hu : 0<u) (hv : 0<v)
    (dvd : (8*Q*D^2) ∣ u*v*(u+v))
    (span : (u+v)^2 ≤ 392*Q) : D^4 < 60000*Q := by
  have span' : (1:Int)*(u+v)^2 ≤ 4*Q*98 := by rw [Int.one_mul]; omega
  have h := aligned_three_integer hQ hu hv (by decide) dvd span'
  change 16*D^4 ≤ 941192*Q at h
  omega

private theorem fourth_mono {a b : Int} (nn : 0≤a) (ab : a≤b) : a^4≤b^4 := by
  have nb := Int.le_trans nn ab
  have sq := mul_le_mul_nn ab ab nn nb
  have h := mul_le_mul_nn sq sq (Int.mul_nonneg nn nn) (Int.mul_nonneg nb nb)
  rw [show (a*a)*(a*a)=a^4 by grind,show (b*b)*(b*b)=b^4 by grind] at h
  exact h

/-- Numerical consequence when the heaviest columns already dominate
the last columns of the indicated initial segment of primes. Does not
assert the requisite number of columns for an actual progression. -/
theorem third_threshold_s6 {D Q : Int} (large : 143≤D)
    (ratio : D^4 < 1231*Q) : 8*(51:Int)^3 < 4*Q := by
  have h := fourth_mono (by decide) large
  change 418161601 ≤ D^4 at h
  change 1061208 < 4*Q
  omega

theorem third_threshold_s7 {D Q : Int} (large : 221≤D)
    (ratio : D^4 < 977*Q) : 8*(96:Int)^3 < 4*Q := by
  have h := fourth_mono (by decide) large
  change 2385443281 ≤ D^4 at h
  change 7077888 < 4*Q
  omega

theorem third_threshold_s9 {D Q : Int} (large : 7429≤D)
    (ratio : D^4 < 60000*Q) : 8*(2020:Int)^3 < 4*Q := by
  have h := fourth_mono (by decide) large
  change 3045940625581681 ≤ D^4 at h
  change 65939264000 < 4*Q
  omega

end StrongRudin.TripleRootBound

#print axioms StrongRudin.TripleRootBound.aligned_three_integer

#print axioms StrongRudin.TripleRootBound.bound_span25
#print axioms StrongRudin.TripleRootBound.bound_span27
#print axioms StrongRudin.TripleRootBound.bound_span98

#print axioms StrongRudin.TripleRootBound.third_threshold_s6
#print axioms StrongRudin.TripleRootBound.third_threshold_s7
#print axioms StrongRudin.TripleRootBound.third_threshold_s9
