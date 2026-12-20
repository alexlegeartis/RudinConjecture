/-! Executable two-stage search, using only Lean's core library.
The proofs are in StrongRudin.Search. -/
namespace StrongRudin.Search

abbrev Shape := Nat × Nat × Nat

/-- A quartet is stored once, up to translation, positive scaling and reversal. -/
def key (b c d : Nat) : Shape :=
  let g := Nat.gcd b (Nat.gcd c d)
  if b+c ≤ d then (b/g,c/g,d/g) else ((d-c)/g,(d-b)/g,d/g)

def lookup (keep : Shape → Bool) (i j k l : Nat) := keep (key (j-i) (k-i) (l-i))

abbrev Test := Nat → Nat → Nat → Nat → Bool

/-- The selected prefix can be stored in reverse order. Only pairs in
increasing order contribute a test for the two new entries. -/
def extend (ok : Test) (p candidates : List Nat) (a : Nat) : List Nat :=
  candidates.filter fun b => decide (a < b) && p.all fun i =>
    p.all fun j => decide (j ≤ i) || ok i j a b

/-- The untrusted selector points to just one forbidden quartet per
complete list. An invalid suggestion can never reject the list. -/
abbrev Pick := List Nat → Nat × Nat × Nat × Nat

def finish (ok : Test) (pick : Pick) (p : List Nat) : Bool :=
  let (a,b,c,d) := pick p
  decide (a ∈ p ∧ b ∈ p ∧ c ∈ p ∧ d ∈ p ∧ a < b ∧ b < c ∧ c < d) && !ok a b c d

/-- Postponement can only enlarge the set of candidates. -/
def early (ok : Test) (i j k l : Nat) : Bool :=
  let (b,_,d) := key (j-i) (k-i) (l-i)
  decide (1212 < d ∧ 64 < b) || ok i j k l

/-- The budget is the number of missing entries. The test of the next
bound does not remove larger candidates from the tail. -/
def empty (ok : Test) (pick : Pick) (limit : Nat → Nat) : Nat → List Nat → List Nat → Bool
  | 0, p, _ => finish ok pick p
  | r+1, p, v =>
      decide (v.length < r+1) || v.all fun a =>
        decide (limit p.length < a) || empty ok pick limit r (a::p) (extend (early ok) p v a)

/-- No list with first entry zero and `last` further entries. -/
def check (ok : Test) (limit : Nat → Nat) (last : Nat) (pick : Pick := fun _ => (0,0,0,0)) : Bool :=
  empty ok pick limit last [0] ((List.range (limit last)).map (·+1))

end StrongRudin.Search
