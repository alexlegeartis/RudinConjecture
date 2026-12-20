/-! Executable prefix search, using only Lean's core library.
The proofs are in StrongRudin.Search. -/
namespace StrongRudin.Search

abbrev Shape := Nat × Nat × Nat

/-- A quartet is stored once, up to translation, positive scaling and reversal. -/
def key (b c d : Nat) : Shape :=
  let g := Nat.gcd b (Nat.gcd c d)
  if b+c ≤ d then (b/g,c/g,d/g) else ((d-c)/g,(d-b)/g,d/g)

def lookup (keep : Shape → Bool) (i j k l : Nat) := keep (key (j-i) (k-i) (l-i))

/-- Bit d of row b c permits the quartet 0,b,c,d. -/
abbrev Rows := Nat → Nat → Nat

/-- Try a set bit and erase it. Running out of fuel fails closed. -/
def bits (f : Nat → Bool) : Nat → Nat → Bool
  | 0, v => v == 0
  | r+1, v =>
    if v == 0 then true else
    let i := v.log2
    f i && bits f r (v ^^^ (2^i))

def restrict (f : Nat → Nat) : List Nat → Nat → Nat
  | [], v => v
  | i::p, v => restrict f p (v &&& f i)

/-- For each pair i < j in the reversed prefix, intersect with the translated row. -/
def refineTail (row : Rows) (a : Nat) : List Nat → Nat → Nat
  | [], v => v
  | j::p, v =>
    refineTail row a p (restrict (fun i => row (j-i) (a-i) <<< i) p v)

/-- Reserve the last r hits from right to left. At each step the highest
available bit within the bound is at least as far as any feasible choice. -/
def choices (s : Nat) : Nat → Nat → Nat → Nat
  | h, 0, v => v &&& (2^(s*h+1)-1)
  | h, r+1, v =>
    let next := choices s (h+1) r v
    v &&& (2^(min (s*h+1) next.log2)-1)

def walk (row : Rows) (s : Nat) : Nat → List Nat → Nat → Bool
  | 0, _, _ => false
  | r+1, p, v =>
    if v == 0 then true else
    let hi := s*p.length+1
    bits (fun a => walk row s r (a::p)
      (refineTail row a p (v ^^^ (v &&& (2^(a+1)-1))))) hi (choices s p.length r v)

def check (row : Rows) (s last : Nat) : Bool := walk row s last [0] (2^(s*last+1)-2)

end StrongRudin.Search
