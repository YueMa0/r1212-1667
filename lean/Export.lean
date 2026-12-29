import Extension.Projection

/-! Prints the graph of the proof, one line per vertex; character j of line i is 1 if i and j are adjacent (red).
    usage: lake env lean --run Export.lean -/

open RamseyIncrement.Extension

theorem bit_spec (i j : Fin size) : (rowR i.val).testBit j.val = true ↔ G.Adj i j := Iff.rfl

def main : IO Unit := do
  for i in [:size] do
    let r := rowR i
    let mut s := ""
    for j in [:size] do s := s.push (if r.testBit j then '1' else '0')
    IO.println s
