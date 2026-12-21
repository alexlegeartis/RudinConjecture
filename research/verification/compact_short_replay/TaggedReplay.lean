import StrongRudin.RefinementReplay

namespace StrongRudin.Search.Compact
abbrev Tag := List Nat → Nat → Bool

def taggedWalk (cut : Tag) (row : Rows) (s : Nat) : Nat → List Nat → Nat → Bool
  | 0, _, _ => false
  | r+1, p, v =>
    if v == 0 then true else
      bits (fun a => cut p a || taggedWalk cut row s r (a::p) (advance row a p v))
        (s*p.length+1) (choices s p.length r v)

inductive TaggedPath (cut : Tag) (row : Rows) (s : Nat) : Nat → List Nat → Nat → Prop
  | done (p : List Nat) (v : Nat) : TaggedPath cut row s 0 p v
  | step {r : Nat} {p : List Nat} {v : Nat} (a : Nat)
      (live : (choices s p.length r v).testBit a = true)
      (keep : cut p a = false)
      (tail : TaggedPath cut row s r (a::p) (advance row a p v)) :
      TaggedPath cut row s (r+1) p v

private theorem reaches {f : Nat → Bool} {n v a : Nat}
    (live : v.testBit a = true) (pass : bits f n v = true) : f a = true := by
  induction n generalizing v with
  | zero =>
    have hv : v = 0 := by simpa [bits] using pass
    simp [hv] at live
  | succ n ih =>
    have hv : v ≠ 0 := by intro h; simp [h] at live
    simp only [bits, beq_iff_eq, hv, ↓reduceIte, Bool.and_eq_true] at pass
    by_cases h : v.log2 = a
    · exact h ▸ pass.1
    · exact ih (v := v ^^^ (2^v.log2)) (by simp [live,h]) pass.2

theorem TaggedPath.no_success {cut : Tag} {row : Rows} {s r : Nat}
    {p : List Nat} {v : Nat} (path : TaggedPath cut row s r p v) :
    taggedWalk cut row s r p v = false := by
  induction path with
  | done => rfl
  | @step r p v a live keep tail ih =>
    have hv : v ≠ 0 := by
      have ha : v.testBit a = true := by
        cases r <;> simp only [choices, Nat.testBit_and, Bool.and_eq_true] at live <;> exact live.1
      intro hz
      simp [hz] at ha
    cases z : taggedWalk cut row s (r+1) p v with
    | false => rfl
    | true =>
      simp only [taggedWalk, beq_iff_eq, hv, ↓reduceIte] at z
      have hit := reaches live z
      simp [keep,ih] at hit

/-- The actual witness supplies the same chosen offsets and confirms
that its prefixes do not trigger a certified arithmetic tag. -/
inductive WitnessPath (row : Rows) (s : Nat) :
    Nat → List Nat → Nat → List Nat → Prop
  | done (p : List Nat) (v : Nat) : WitnessPath row s 0 p v []
  | step {r : Nat} {p : List Nat} {v : Nat} {xs : List Nat} (a : Nat)
      (live : (choices s p.length r v).testBit a = true)
      (tail : WitnessPath row s r (a::p) (advance row a p v) xs) :
      WitnessPath row s (r+1) p v (a::xs)

def avoids (cut : Tag) (p : List Nat) : List Nat → Prop
  | [] => True
  | a::xs => cut p a=false ∧ avoids cut (a::p) xs

theorem WitnessPath.to_tagged {cut : Tag} {row : Rows} {s r : Nat}
    {p xs : List Nat} {v : Nat} (path : WitnessPath row s r p v xs) (safe : avoids cut p xs) :
    TaggedPath cut row s r p v := by
  induction path with
  | done => exact .done _ _
  | step a live tail ih =>
    exact .step a live safe.1 (ih safe.2)

theorem avoids_or {c d : Tag} {p xs : List Nat}
    (hc : avoids c p xs) (hd : avoids d p xs) :
    avoids (fun p a => c p a || d p a) p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons a xs ih =>
    exact ⟨by simp [hc.1,hd.1],ih hc.2 hd.2⟩

#print axioms TaggedPath.no_success
end StrongRudin.Search.Compact
