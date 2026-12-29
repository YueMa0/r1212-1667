module

public import Extension.Masks

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000

namespace RamseyIncrement.Extension

def checkSym (i : ℕ) : Bool := allLT size fun j =>
  (rowR i).testBit j == (rowR j).testBit i

def checkTail (i j : ℕ) : Bool :=
  ((idealTail i).testBit (j-1596) == (rowR (vt i)).testBit (vt j)) &&
  ((repeats i).testBit (j-1596) == decide (vt i = vt j))

theorem vt_ok : allLT 48 (fun i => decide (vt (1596 + i) < 1596)) = true := by
  decide +kernel

theorem tail_ok : allLT 48 (fun i => allLT 48 (fun j =>
    checkTail (1596+i) (1596+j))) = true := by decide +kernel

theorem diag_ok : allLT size (fun i => !(rowR i).testBit i) = true := by
  decide +kernel


theorem sym_1596 : allLT 5 (fun j => checkSym (1596+j)) = true := by
  decide +kernel

theorem sym_1601 : allLT 5 (fun j => checkSym (1601+j)) = true := by
  decide +kernel

theorem sym_1606 : allLT 5 (fun j => checkSym (1606+j)) = true := by
  decide +kernel

theorem sym_1611 : allLT 5 (fun j => checkSym (1611+j)) = true := by
  decide +kernel

theorem sym_1616 : allLT 5 (fun j => checkSym (1616+j)) = true := by
  decide +kernel

theorem sym_1621 : allLT 5 (fun j => checkSym (1621+j)) = true := by
  decide +kernel

theorem sym_1626 : allLT 5 (fun j => checkSym (1626+j)) = true := by
  decide +kernel

theorem sym_1631 : allLT 5 (fun j => checkSym (1631+j)) = true := by
  decide +kernel

theorem sym_1636 : allLT 5 (fun j => checkSym (1636+j)) = true := by
  decide +kernel

theorem sym_1641 : allLT 5 (fun j => checkSym (1641+j)) = true := by
  decide +kernel

theorem sym_1646 : allLT 5 (fun j => checkSym (1646+j)) = true := by
  decide +kernel

theorem sym_1651 : allLT 5 (fun j => checkSym (1651+j)) = true := by
  decide +kernel

theorem sym_1656 : allLT 5 (fun j => checkSym (1656+j)) = true := by
  decide +kernel

theorem sym_1661 : allLT 5 (fun j => checkSym (1661+j)) = true := by
  decide +kernel

theorem sym_extra {i : ℕ} (hi : 1596 ≤ i) (hu : i < size) : checkSym i = true := by
  unfold size at hu
  by_cases h1596 : i < 1601
  · have h := getLT sym_1596 (i:=i-1596) (by omega)
    rwa [Nat.add_sub_of_le (show 1596 ≤ i by omega)] at h
  by_cases h1601 : i < 1606
  · have h := getLT sym_1601 (i:=i-1601) (by omega)
    rwa [Nat.add_sub_of_le (show 1601 ≤ i by omega)] at h
  by_cases h1606 : i < 1611
  · have h := getLT sym_1606 (i:=i-1606) (by omega)
    rwa [Nat.add_sub_of_le (show 1606 ≤ i by omega)] at h
  by_cases h1611 : i < 1616
  · have h := getLT sym_1611 (i:=i-1611) (by omega)
    rwa [Nat.add_sub_of_le (show 1611 ≤ i by omega)] at h
  by_cases h1616 : i < 1621
  · have h := getLT sym_1616 (i:=i-1616) (by omega)
    rwa [Nat.add_sub_of_le (show 1616 ≤ i by omega)] at h
  by_cases h1621 : i < 1626
  · have h := getLT sym_1621 (i:=i-1621) (by omega)
    rwa [Nat.add_sub_of_le (show 1621 ≤ i by omega)] at h
  by_cases h1626 : i < 1631
  · have h := getLT sym_1626 (i:=i-1626) (by omega)
    rwa [Nat.add_sub_of_le (show 1626 ≤ i by omega)] at h
  by_cases h1631 : i < 1636
  · have h := getLT sym_1631 (i:=i-1631) (by omega)
    rwa [Nat.add_sub_of_le (show 1631 ≤ i by omega)] at h
  by_cases h1636 : i < 1641
  · have h := getLT sym_1636 (i:=i-1636) (by omega)
    rwa [Nat.add_sub_of_le (show 1636 ≤ i by omega)] at h
  by_cases h1641 : i < 1646
  · have h := getLT sym_1641 (i:=i-1641) (by omega)
    rwa [Nat.add_sub_of_le (show 1641 ≤ i by omega)] at h
  by_cases h1646 : i < 1651
  · have h := getLT sym_1646 (i:=i-1646) (by omega)
    rwa [Nat.add_sub_of_le (show 1646 ≤ i by omega)] at h
  by_cases h1651 : i < 1656
  · have h := getLT sym_1651 (i:=i-1651) (by omega)
    rwa [Nat.add_sub_of_le (show 1651 ≤ i by omega)] at h
  by_cases h1656 : i < 1661
  · have h := getLT sym_1656 (i:=i-1656) (by omega)
    rwa [Nat.add_sub_of_le (show 1656 ≤ i by omega)] at h
  by_cases h1661 : i < 1666
  · have h := getLT sym_1661 (i:=i-1661) (by omega)
    rwa [Nat.add_sub_of_le (show 1661 ≤ i by omega)] at h
  omega

end RamseyIncrement.Extension
