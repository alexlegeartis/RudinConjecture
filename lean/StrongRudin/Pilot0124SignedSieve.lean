import Lean

namespace StrongRudin.Quartet.Pilot0124.SignedSieve

abbrev Pair := Int × Int

def entry (a : Array Pair) (i : Nat) : Pair := a.getD i (0,0)

def next (p : Int) (a : Array Pair) (m : Nat) : Pair :=
  let j := m/2
  let (X,Z) := entry a j
  let (U,V) := entry a (j+1)
  if m%2=0 then
    ((X*X-12*Z*Z)^2%p, (4*X*Z*(X+2*Z)*(X+6*Z))%p)
  else
    ((X*U-12*Z*V)^2%p, (2*(X*V-U*Z)^2)%p)

def trace (p : Int) : Nat → Array Pair
  | 0 => #[(0,0),(2,1)]
  | n+1 =>
      let a := trace p n
      a.push (next p a (n+2))

def raw (X Z i : Int) : Int := (8*Z+(X-2*Z)*i)*(8*Z)

/-- No denominator inversion: if Z vanishes at a test prime, the
corresponding zero residue is retained rather than excluded. -/
theorem homogeneous_square {A q X Z i r s b c : Int}
    (A0 : A≠0) (anchor : A=r*r) (hit : A+q*i=s*s)
    (bezout : b*A+c*q=1)
    (slope : A*(X-2*Z)=(8*Z)*q) :
    ∃ y : Int, raw X Z i=y*y := by
  let w := b*(8*Z)+c*(X-2*Z)
  have aw : A*w=8*Z := by dsimp [w]; grind
  have same : A*(X-2*Z)=A*(w*q) := by rw [←Int.mul_assoc,aw]; exact slope
  have qeq := Int.eq_of_mul_eq_mul_left A0 same
  refine ⟨w*r*s,?_⟩
  unfold raw
  rw [qeq,←aw]
  grind

def primes : List Int := [193,197,199,211,223,227,229,257,271]

def squares (p : Nat) : Nat :=
  (List.range p).foldl (fun s k => s ||| 2^((k*k)%p)) 0

def fixture : List (Int × Array Pair × Nat) :=
  primes.map (fun p => (p,trace p 106,squares p.toNat))

def extra (i : Fin 5) : Int :=
  match i.val with
  | 0 => -3 | 1 => -2 | 2 => 5 | 3 => 6 | _ => 7

def passes (m : Nat) (i : Int) (q : Int × Array Pair × Nat) : Bool :=
  let (X,Z) := entry q.2.1 m
  q.2.2.testBit ((raw X Z i)%q.1).toNat

set_option maxRecDepth 140000
set_option maxHeartbeats 80000000
/-- All 265 candidate pairs (odd multiplier 3..107, signed fifth
offset) have a modular obstruction in one of the nine primes. -/
theorem all_filtered : ∀ m : Fin 53, ∀ i : Fin 5,
    fixture.all (passes (2*m.val+3) (extra i)) = false := by decide +kernel

private theorem bits_fold_mem (p : Nat) (l : List Nat) (v n : Nat) (hn : n∈l) :
    ((l.foldl (fun s k => s ||| 2^((k*k)%p)) v).testBit ((n*n)%p)) = true := by
  have keep : ∀ (l : List Nat) (v k : Nat), v.testBit k=true →
      ((l.foldl (fun s z => s ||| 2^((z*z)%p)) v).testBit k) = true := by
    intro l
    induction l with
    | nil => intro v k h; exact h
    | cons a l ih =>
      intro v k h
      rw [List.foldl_cons]
      exact ih _ _ (by simp [Nat.testBit_or,h])
  induction l generalizing v with
  | nil => simp at hn
  | cons a l ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hn with e|h
    · subst a
      exact keep _ _ _ (by simp [Nat.testBit_or])
    · exact ih _ h

private theorem bits_square {p y : Int} (hp : 0<p) :
    (squares p.toNat).testBit (((y*y)%p).toNat) = true := by
  let k := (y%p).toNat
  have co : (k:Int)=y%p := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have pm : (p.toNat:Int)=p := Int.toNat_of_nonneg (Int.le_of_lt hp)
  have ct : (k:Int)<(p.toNat:Int) := by rw [co,pm]; exact Int.emod_lt_of_pos _ hp
  have hk : k<p.toNat := by omega
  have h := bits_fold_mem p.toNat (List.range p.toNat) 0 k (List.mem_range.mpr hk)
  have eq : (k*k)%p.toNat=((y*y)%p).toNat := by
    apply Int.ofNat_inj.mp
    rw [Int.natCast_emod,Int.natCast_mul,pm,co,←Int.mul_emod,
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  simpa only [squares,eq] using h

private theorem addC {p a b c d : Int} (h : a%p=b%p) (g : c%p=d%p) :
    (a+c)%p=(b+d)%p := by
  calc
    _ = (a%p+c%p)%p := Int.add_emod _ _ _
    _ = _ := by rw [h,g,←Int.add_emod]

private theorem mulC {p a b c d : Int} (h : a%p=b%p) (g : c%p=d%p) :
    (a*c)%p=(b*d)%p := by
  calc
    _ = (a%p*(c%p))%p := Int.mul_emod _ _ _
    _ = _ := by rw [h,g,←Int.mul_emod]

private theorem subC {p a b c d : Int} (h : a%p=b%p) (g : c%p=d%p) :
    (a-c)%p=(b-d)%p := by
  calc
    _ = (a%p-c%p)%p := Int.sub_emod _ _ _
    _ = _ := by rw [h,g,←Int.sub_emod]

private theorem raw_congr {p X Z U V i : Int} (x : X%p=U%p) (z : Z%p=V%p) :
    raw X Z i%p=raw U V i%p := by
  have zz := mulC (rfl : (8:Int)%p=8%p) z
  have rz := mulC (rfl : (2:Int)%p=2%p) z
  exact mulC (addC zz (mulC (subC x rz) rfl)) zz

/-- Direct connection of the finite table to the mathematical
obstruction; only the actual multiplier-coordinate transport remains
as a hypothesis. No verification of a C++ table is invoked. -/
theorem no_extra_of_modcoords (m : Fin 53) (i : Fin 5) {X Z : Int}
    (coords : ∀ p∈primes, let t := entry (trace p 106) (2*m.val+3)
      ; t.1%p=X%p ∧ t.2%p=Z%p)
    (sq : ∃ y : Int, raw X Z (extra i)=y*y) : False := by
  obtain ⟨y,sy⟩ := sq
  have h : fixture.all (passes (2*m.val+3) (extra i)) = true := by
    apply List.all_eq_true.mpr
    intro q hq
    obtain ⟨p,hp,e⟩ := List.mem_map.mp hq
    subst q
    have ppos : 0<p := by
      simp only [primes,List.mem_cons,List.not_mem_nil,or_false] at hp
      omega
    have hc := coords p hp
    unfold passes
    dsimp only
    rw [raw_congr hc.1 hc.2,sy]
    exact bits_square ppos
  rw [all_filtered m i] at h
  contradiction

/-- Glue to the literal signed slope relation using a Bézout witness for
the anchor and step (equivalently for the absolute step). -/
theorem record_no_fifth_if_bounded_mul (m : Fin 53) (i : Fin 5)
    {A q X Z r s b c : Int} (A0 : A≠0)
    (anchor : A=r*r) (hit : A+q*(extra i)=s*s)
    (bezout : b*A+c*q=1) (slope : A*(X-2*Z)=(8*Z)*q)
    (coords : ∀ p∈primes, let t := entry (trace p 106) (2*m.val+3)
      ; t.1%p=X%p ∧ t.2%p=Z%p) : False :=
  no_extra_of_modcoords m i coords (homogeneous_square A0 anchor hit bezout slope)

end StrongRudin.Quartet.Pilot0124.SignedSieve

#print axioms StrongRudin.Quartet.Pilot0124.SignedSieve.homogeneous_square
#print axioms StrongRudin.Quartet.Pilot0124.SignedSieve.all_filtered

#print axioms StrongRudin.Quartet.Pilot0124.SignedSieve.no_extra_of_modcoords

#print axioms StrongRudin.Quartet.Pilot0124.SignedSieve.record_no_fifth_if_bounded_mul
