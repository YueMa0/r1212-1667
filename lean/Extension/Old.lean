/- Verify all 1,272,810 pairs of the induced graph by two cyclic blocks of residues. -/
module
public import Extension.Masks
public import RamseyIncrement.R1212.Mathon
@[expose] public section
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 3000
set_option Elab.async false

namespace RamseyIncrement.Extension
open R1212 MV

def mv (i : ℕ) : MV :=
  if i < 797 then A i else if i < 1594 then B (i-797 : ℕ)
  else if i = 1594 then a else b

def pos : MV → ℕ
  | .inl x => x.val
  | .inr (.inl y) => 797 + y.val
  | .inr (.inr false) => 1594
  | .inr (.inr true) => 1595

theorem pos_mv {i : ℕ} (hi : i < 1596) : pos (mv i) = i := by
  unfold mv
  split
  · rename_i h
    simp only [pos, ZMod.val_natCast, Nat.mod_eq_of_lt h]
  split
  · have h : i - 797 < 797 := by omega
    simp only [pos, ZMod.val_natCast, Nat.mod_eq_of_lt h]
    omega
  split <;> simp only [pos] <;> omega

theorem mv_inj {i j : ℕ} (hi : i < 1596) (hj : j < 1596) (h : mv i = mv j) : i = j := by
  simpa only [pos_mv hi, pos_mv hj] using congrArg pos h

def win (s i : ℕ) := (s >>> (797 - i)) &&& (2^797 - 1)
def pairRow (l r z : ℕ) := l ||| (r <<< 797) ||| 2^z
def formula (i : ℕ) :=
  if i < 797 then pairRow (win qrMask i) (win nsMask i) 1594
  else if i < 1594 then pairRow (win nsMask (i-797)) (win qrMask (i-797)) 1595
  else if i = 1594 then 2^797-1 else (2^797-1) <<< 797

theorem qr_spec : allLT 1594 (fun t => qrMask.testBit t == decide (QR (t : F))) = true := by
  decide +kernel
theorem ns_spec : allLT 1594 (fun t => nsMask.testBit t == decide (¬ IsSquare (t : F))) = true := by
  decide +kernel

theorem table : allLT 1596 (fun i => (rowR i &&& vMask) == formula i) = true := by
  decide +kernel

theorem qr_win {i j : ℕ} (hi : i < 797) (hj : j < 797) :
    (win qrMask i).testBit j = true ↔ QR ((i : F) - (j : F)) := by
  have h := getLT qr_spec (i:=797-i+j) (by omega)
  simp only [beq_iff_eq] at h
  rw [show ((797-i+j : ℕ) : F) = j - (i : F) by
    rw [Nat.cast_add, Nat.cast_sub hi.le, ZMod.natCast_self]; abel] at h
  simp only [win, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, Bool.and_true, h, decide_eq_true_eq]
  exact ⟨QR_sub_comm, QR_sub_comm⟩

theorem ns_win {i j : ℕ} (hi : i < 797) (hj : j < 797) :
    (win nsMask i).testBit j = true ↔ ¬ IsSquare ((i : F) - (j : F)) := by
  have h := getLT ns_spec (i:=797-i+j) (by omega)
  simp only [beq_iff_eq] at h
  rw [show ((797-i+j : ℕ) : F) = j - (i : F) by
    rw [Nat.cast_add, Nat.cast_sub hi.le, ZMod.natCast_self]; abel] at h
  simp only [win, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, Bool.and_true, h, decide_eq_true_eq]
  exact ⟨nsq_sub_comm, nsq_sub_comm⟩

theorem low {i j z s t : ℕ} (hz : 1594 ≤ z) (hj : j < 797) :
    (pairRow (win s i) (win t i) z).testBit j = (win s i).testBit j := by
  simp [pairRow, Nat.testBit_or, Nat.testBit_shiftLeft,
    show ¬j ≥ 797 by omega, show z ≠ j by omega]
theorem high {i j z s t : ℕ} (hz : 1594 ≤ z) (hj : 797 ≤ j) (hj' : j < 1594) :
    (pairRow (win s i) (win t i) z).testBit j = (win t i).testBit (j-797) := by
  have f : (win s i).testBit j = false := by
    rw [win, Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_false (Nat.not_lt.mpr hj), Bool.and_false]
  simp [pairRow, Nat.testBit_or, Nat.testBit_shiftLeft, hj, f,
    show z ≠ j by omega]
theorem poles {i j z s t : ℕ} (hj : 1594 ≤ j) :
    (pairRow (win s i) (win t i) z).testBit j = decide (z = j) := by
  simp only [pairRow, win, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_two_pow,
    Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  simp [show ¬j < 797 by omega, show ¬j-797 < 797 by omega]

theorem ns_ne {x y : F} (h : ¬ IsSquare (x-y)) : x ≠ y :=
  fun e => h (by rw [e, sub_self]; exact ⟨0, by simp⟩)

theorem formula_spec {i j : ℕ} (hi : i < 1596) (hj : j < 1596) :
    (formula i).testBit j = true ↔ mathon.Adj (mv i) (mv j) := by
  change _ ↔ mathonAdj _ _
  by_cases ia : i < 797
  · simp only [formula, mv, ite_eq_left ia]
    by_cases ja : j < 797
    · rw [low (by decide) ja, ite_eq_left ja]
      exact qr_win ia ja
    rw [ite_eq_right ja]
    by_cases jb : j < 1594
    · rw [high (by decide) (by omega) jb, ite_eq_left jb, ns_win ia (by omega)]
      exact ⟨fun h => ⟨ns_ne h,h⟩, And.right⟩
    rw [ite_eq_right jb, poles (by omega)]
    split <;> simp [mathonAdj] <;> omega
  simp only [formula, mv, ite_eq_right ia]
  by_cases ib : i < 1594
  · rw [ite_eq_left ib, ite_eq_left ib]
    have is : i - 797 < 797 := by omega
    by_cases ja : j < 797
    · rw [low (by decide) ja, ite_eq_left ja, ns_win is ja]
      exact ⟨fun h => ⟨ns_ne (nsq_sub_comm h),nsq_sub_comm h⟩, fun h => nsq_sub_comm h.2⟩
    rw [ite_eq_right ja]
    by_cases jb : j < 1594
    · rw [high (by decide) (by omega) jb, ite_eq_left jb]
      exact qr_win is (by omega)
    rw [ite_eq_right jb, poles (by omega)]
    have : j = 1594 ∨ j = 1595 := by omega
    rcases this with rfl | rfl <;> simp [mathonAdj]
  rw [ite_eq_right ib, ite_eq_right ib]
  by_cases ja : j < 797
  · rw [ite_eq_left ja]
    split <;> simp only [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one] <;> simp [mathonAdj, ja, show ¬j ≥ 797 by omega]
  rw [ite_eq_right ja]
  by_cases jb : j < 1594
  · rw [ite_eq_left jb]
    split <;> simp only [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one] <;> simp [mathonAdj, ja,
      show j ≥ 797 by omega, show j-797 < 797 by omega]
  rw [ite_eq_right jb]
  split <;> split <;> simp only [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one] <;> simp [mathonAdj,
    ja, show ¬j-797 < 797 by omega]

theorem base_spec {i j : ℕ} (hi : i < 1596) (hj : j < 1596) :
    (rowR i).testBit j = true ↔ mathon.Adj (mv i) (mv j) := by
  have e := getLT table hi
  simp only [beq_iff_eq] at e
  rw [← formula_spec hi hj, ← e, Nat.testBit_and, vMask, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, Bool.and_true]

end RamseyIncrement.Extension
