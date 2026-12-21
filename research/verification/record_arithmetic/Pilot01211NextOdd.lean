import StrongRudin.PilotModBridge
import StrongRudin.Pilot01211ScaledSieve
set_option autoImplicit false
namespace StrongRudin.Quartet.Pilot01211.NextOdd
open ModBridge

open ScaledSieve

def primes : List Nat := [523,389,491,461,229,479,199]
def row (g : Nat) : List (Nat × Nat) := primes.zip
  ((#[[184,192,180,103,93,34,24],[92,96,90,282,161,17,12],
      [410,64,60,188,31,171,8],[46,48,45,141,195,248,6],
      [246,194,36,205,156,390,164],[205,32,30,94,130,325,4],
      [101,83,166,344,46,347,174],[23,24,268,301,212,124,3]] :
      Array (List Nat))[g-1]?.getD [])
def literalMask (p : Nat) : Nat :=
  if p=523 then 11271089768748713683046692686912062822432502776420784858629713058226159614383660019525811417209109161245833029119518048204791286424033373439823041438059048659 else
  if p=389 then 781454403109685730892365377736105128167337980101733391188276713931562579849636714889719622034173783002679600368790259 else
  if p=491 then 1779439111763945702369694638755997340187487023822588993118243918815100471645622575881006230651151621664415720188026247074842836734284736915198704187 else
  if p=461 then 3640530664219605567412746389086058483415677198488266967892158889717636676533318023187884695911330467823771126920858450045985496136039481971 else
  if p=229 then 622496887405363581323637999554697472253602734436003095745513373030971 else
  if p=479 then 205449072277034818126657380418108173221553894028664747894671122195230862373923139354950018208839004430644063918352937444216860073313720197119 else
  if p=199 then 113609121299519182719251449131805282219309388139817713625015 else
  0

set_option maxRecDepth 8000 in
theorem exact_masks : primes.all (fun p => decide (literalMask p=Core.mask p))=true := by
  decide +kernel

private theorem rows_supported (g : Fin 8) :
    (row (g.val+1)).all (fun r => decide (r.1 ∈ primes))=true := by
  have h : ∀ j : Fin 8, (row (j.val+1)).all (fun r => decide (r.1 ∈ primes))=true := by decide +kernel
  exact h g

def applyMask (r : Nat × Nat) (xs : List Nat) : List Nat :=
  let bm := literalMask r.1
  xs.filter fun i => bm.testBit ((1+(r.2:Int)*((i:Int)-96)) % r.1).toNat
def survivors (g : Nat) : List Nat :=
  (row g).foldr applyMask (List.range 193)

theorem masks_sound {rs : List (Nat × Nat)} {xs : List Nat} {i : Nat}
    (h : i∈xs) (u : ∀ r∈rs, r.1∈primes) (p : ∀ r∈rs, Core.accepts r i=true) :
    i∈rs.foldr applyMask xs := by
  induction rs with
  | nil => exact h
  | cons r rs ih =>
    apply List.mem_filter.mpr
    have same := of_decide_eq_true (List.all_eq_true.mp exact_masks _ (u r (List.mem_cons_self ..)))
    refine ⟨ih (fun q hq => u q (List.mem_cons_of_mem _ hq))
      (fun q hq => p q (List.mem_cons_of_mem _ hq)),?_⟩
    unfold applyMask at *
    rw [same]
    exact p r (List.mem_cons_self ..)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem rows_at_71 (g : Fin 8) :
    (row (g.val+1)).all (validScaled 71 (g.val+1))=true ∧
    (survivors (g.val+1)).length≤6 := by
  have all : ∀ z : Fin 8, (row (z.val+1)).all (validScaled 71 (z.val+1))=true ∧
    (survivors (z.val+1)).length≤6 := by decide +kernel
  exact all g

/-- Unlike a height assumption, the literal row refutes any nine-hit
candidate conditional only on this particular signed slope equation. -/
theorem no_nine_at_71 {a d x u v : Int} {g : Nat} (hg : 0<g) (bound : g≤8)
    (sl : a*((V 71).1-2*(V 71).2)=(22*(g:Int)*(V 71).2)*d)
    (bez : u*a+v*d=1) (aSq : x^2=a)
    {xs : List Nat} (nd : xs.Nodup)
    (hits : ∀ i∈xs, i<193 ∧ ∃ y : Int, y^2=a+d*((i:Int)-96)) :
    xs.length≤6 := by
  let G : Fin 8 := ⟨g-1,by omega⟩
  have test := rows_at_71 G
  have E : G.val+1=g := by dsimp [G]; omega
  have S := rows_supported G
  rw [E] at test S
  have incl : xs ⊆ survivors g := by
    intro i hi
    obtain ⟨rng,y,hey⟩ := hits i hi
    apply masks_sound (List.mem_range.mpr rng)
    · intro r hr
      exact of_decide_eq_true (List.all_eq_true.mp S _ hr)
    · rintro ⟨p,r⟩ hr
      obtain ⟨hp,H⟩ := matches_scaled (List.all_eq_true.mp test.1 _ hr) sl
      exact accepts_of_match hp H bez aSq hey
  exact Nat.le_trans (nd.length_le_of_subset incl) test.2

#print axioms rows_at_71
#print axioms no_nine_at_71
def supportWitness (g : Nat) : List Nat :=
  ((#[[96,97,98,107],[96,98,100,118],[96,99,102,129],[49,96,100,104,140,159],
      [96,101,106,151],[96,102,108,162],[96,103,110,173],[2,96,104,112,149,184]]
      : Array (List Nat))[g-1]?).getD []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem supports_at_71 (g : Fin 8) :
    survivors (g.val+1)=supportWitness (g.val+1) := by
  have census : ∀ z : Fin 8, survivors (z.val+1)=supportWitness (z.val+1) := by decide +kernel
  exact census g

/-- Signed physical positions in the 97-term window, via literal recentering.
This is a diagnostic beyond the currently proved conditional cutoff. -/
theorem no_nine_at_71_physical {a q e x u v : Int} {j g : Nat}
    (hj : j≤96) (sign : e=1 ∨ e= -1) (hg : 0<g) (gmax : g≤8)
    (sl : (a+q*(j:Int))*((V 71).1-2*(V 71).2) = (22*(g:Int)*(V 71).2)*(e*q))
    (bez : u*(a+q*(j:Int))+v*(e*q)=1) (anchor : x^2=a+q*(j:Int))
    {xs : List Nat} (nd : xs.Nodup)
    (actual : ∀ i∈xs, i≤96 ∧ ∃ y : Int, y^2=a+q*(i:Int)) : xs.length≤6 := by
  let off (i : Nat) : Int := e*((i:Int)-j)+96
  let idx (i : Nat) := (off i).toNat
  have bounded (i : Nat) (hi : i≤96) : 0≤off i ∧ off i≤192 := by
    rcases sign with rfl|rfl <;> dsimp [off] <;> omega
  have icast (i : Nat) (hi : i≤96) : (idx i:Int)=off i :=
    Int.toNat_of_nonneg (bounded i hi).1
  have distinct : (xs.map idx).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro i k hi hk different same
    apply different
    have h : off i=off k := by rw [← icast i (actual i hi).1,← icast k (actual k hk).1,same]
    rcases sign with rfl|rfl <;> dsimp [off] at h <;> omega
  have cap := no_nine_at_71 hg gmax sl bez anchor distinct (by
    intro i hi
    obtain ⟨k, hk,rfl⟩ := List.mem_map.mp hi
    obtain ⟨b,y,hy⟩ := actual k hk
    refine ⟨by have t := (bounded k b).2; rw [← icast k b] at t; omega,y,?_⟩
    rw [hy,icast k b]
    rcases sign with rfl|rfl <;> dsimp [off] <;> grind)
  simpa using cap

#print axioms supports_at_71
#print axioms no_nine_at_71_physical
end StrongRudin.Quartet.Pilot01211.NextOdd
