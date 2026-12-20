import StrongRudin.Checker

/-! A compiled replay using the actual Boolean definitions in the theorem.
The arithmetic table comes from C++. This run supplies no kernel equality. -/
open StrongRudin.Search

def keep (table : ByteArray) (shape : Shape) : Bool :=
  let (b,c,d) := shape
  let i := (d*156+c)*156+b
  if hi : i < table.size then table[i] == 0 else true

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "Expected one table path"
  let data ← IO.FS.readBinFile path
  unless data.size == 156^3 do throw <| IO.userError "Unexpected table size"
  let start ← IO.monoMsNow
  let pass := check (lookup (keep data)) (fun _ => 155) 12
  unless pass do throw <| IO.userError "A list survived"
  IO.println s!"Lean Search.check for 13 hits in [0,155] returned {pass} in {(← IO.monoMsNow) - start} ms."
  IO.println "Compiled evaluation with an external arithmetic table."
