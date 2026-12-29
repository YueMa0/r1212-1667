/- Check that every clique losing two vertices contains a listed witness. -/
module
public import Extension.Equiv
public import Extension.Masks

@[expose] public section
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 3000
set_option Elab.async false

namespace RamseyIncrement.Extension

def templateR (i : ℕ) :=
  (rowR (vt i) &&& vMask) ||| (idealTail i <<< 1596)

def duplicateMask (i : ℕ) :=
  2 ^ vt i ||| (repeats i <<< 1596)

def template (c : Bool) (i : ℕ) :=
  if c then templateR i else copyMask ^^^ templateR i ^^^ duplicateMask i

/-- Defects directed from the extra vertices. A pair of extra copies can occur twice. -/
def dir (c : Bool) (i : ℕ) :=
  let r := rowC c i &&& copyMask
  r ^^^ (r &&& template c i)

def visit (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | t+1, S => if S == 0 then true else
    p (Fast.ilog S) && visit p t (S ^^^ 2 ^ Fast.ilog S)

theorem getVisit {p : ℕ → Bool} {t S : ℕ} (h : visit p t S = true)
    {x : ℕ} (hx : S.testBit x = true) : p x = true := by
  induction t generalizing S with
  | zero => simp [visit] at h
  | succ t ih =>
    rw [visit] at h
    split at h
    · rename_i h0
      simp only [beq_iff_eq] at h0
      simp [h0] at hx
    · rw [Bool.and_eq_true] at h; have ht := h
      by_cases he : Fast.ilog S = x
      · rw [← he]
        exact ht.1
      apply ih ht.2
      rw [Nat.testBit_xor, Nat.testBit_two_pow, hx, decide_eq_false he]
      rfl

def targets (c : Bool) := if c then listR else listB

def fourOK (c : Bool) (P : ℕ) : Bool :=
  visit (fun w => visit (fun x =>
    (targets c).contains (P &&& rowC c w &&& rowC c x)) 128 (P &&& dir c w))
    64 (P &&& extMask)

def edgeOK (c : Bool) (u v : ℕ) : Bool :=
  let P := rowC c u &&& rowC c v
  (P &&& constSet c == 0) &&
    (decide (v < 1596) || (dir c u &&& dir c v == 0)) &&
    fourOK c P

def checkDir (c : Bool) (u : ℕ) : Bool :=
  visit (edgeOK c u) 256 (dir c u)

def checkSingle (c : Bool) : Bool :=
  visit (fun f => (rowC c f &&& constSet c) == 0) 16 (constSet c)

theorem single_ok : ∀ c, checkSingle c = true := by decide +kernel

theorem keys1596 : ∀ c, allLT 4 (fun j => checkDir c (1596+j)) = true := by
  decide +kernel

theorem keys1600 : ∀ c, allLT 4 (fun j => checkDir c (1600+j)) = true := by
  decide +kernel

theorem keys1604 : ∀ c, allLT 4 (fun j => checkDir c (1604+j)) = true := by
  decide +kernel

theorem keys1608 : ∀ c, allLT 4 (fun j => checkDir c (1608+j)) = true := by
  decide +kernel

theorem keys1612 : ∀ c, allLT 4 (fun j => checkDir c (1612+j)) = true := by
  decide +kernel

theorem keys1616 : ∀ c, allLT 4 (fun j => checkDir c (1616+j)) = true := by
  decide +kernel

theorem keys1620 : ∀ c, allLT 4 (fun j => checkDir c (1620+j)) = true := by
  decide +kernel

theorem keys1624 : ∀ c, allLT 4 (fun j => checkDir c (1624+j)) = true := by
  decide +kernel

theorem keys1628 : ∀ c, allLT 4 (fun j => checkDir c (1628+j)) = true := by
  decide +kernel

theorem keys1632 : ∀ c, allLT 4 (fun j => checkDir c (1632+j)) = true := by
  decide +kernel

theorem keys1636 : ∀ c, allLT 4 (fun j => checkDir c (1636+j)) = true := by
  decide +kernel

theorem keys1640 : ∀ c, allLT 4 (fun j => checkDir c (1640+j)) = true := by
  decide +kernel

theorem dirs_ok (c : Bool) {u : ℕ} (h : 1596 ≤ u) (hu : u < copies) :
    checkDir c u = true := by
  unfold copies at hu
  by_cases e1596 : u < 1600
  · have he := getLT (keys1596 c) (i:=u-1596) (by omega)
    rwa [Nat.add_sub_of_le (show 1596 ≤ u by omega)] at he
  by_cases e1600 : u < 1604
  · have he := getLT (keys1600 c) (i:=u-1600) (by omega)
    rwa [Nat.add_sub_of_le (show 1600 ≤ u by omega)] at he
  by_cases e1604 : u < 1608
  · have he := getLT (keys1604 c) (i:=u-1604) (by omega)
    rwa [Nat.add_sub_of_le (show 1604 ≤ u by omega)] at he
  by_cases e1608 : u < 1612
  · have he := getLT (keys1608 c) (i:=u-1608) (by omega)
    rwa [Nat.add_sub_of_le (show 1608 ≤ u by omega)] at he
  by_cases e1612 : u < 1616
  · have he := getLT (keys1612 c) (i:=u-1612) (by omega)
    rwa [Nat.add_sub_of_le (show 1612 ≤ u by omega)] at he
  by_cases e1616 : u < 1620
  · have he := getLT (keys1616 c) (i:=u-1616) (by omega)
    rwa [Nat.add_sub_of_le (show 1616 ≤ u by omega)] at he
  by_cases e1620 : u < 1624
  · have he := getLT (keys1620 c) (i:=u-1620) (by omega)
    rwa [Nat.add_sub_of_le (show 1620 ≤ u by omega)] at he
  by_cases e1624 : u < 1628
  · have he := getLT (keys1624 c) (i:=u-1624) (by omega)
    rwa [Nat.add_sub_of_le (show 1624 ≤ u by omega)] at he
  by_cases e1628 : u < 1632
  · have he := getLT (keys1628 c) (i:=u-1628) (by omega)
    rwa [Nat.add_sub_of_le (show 1628 ≤ u by omega)] at he
  by_cases e1632 : u < 1636
  · have he := getLT (keys1632 c) (i:=u-1632) (by omega)
    rwa [Nat.add_sub_of_le (show 1632 ≤ u by omega)] at he
  by_cases e1636 : u < 1640
  · have he := getLT (keys1636 c) (i:=u-1636) (by omega)
    rwa [Nat.add_sub_of_le (show 1636 ≤ u by omega)] at he
  by_cases e1640 : u < 1644
  · have he := getLT (keys1640 c) (i:=u-1640) (by omega)
    rwa [Nat.add_sub_of_le (show 1640 ≤ u by omega)] at he
  omega

end RamseyIncrement.Extension
