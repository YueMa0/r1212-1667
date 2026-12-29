/- Translate the kernel-checked masks into obstructions to the projection. -/
module
public import Extension.Projection
public import RamseyIncrement.R1658.Defect

@[expose] public section
set_option maxHeartbeats 1100000
set_option maxRecDepth 8000
set_option exponentiation.threshold 3000

namespace RamseyIncrement.Extension
open R1212

def isConst (c : Bool) (u : ℕ) : Prop := (constSet c).testBit u = true

theorem const_iff (c : Bool) (u : ℕ) : isConst c u ↔
    if c then 1644 ≤ u ∧ u < 1655 else 1655 ≤ u ∧ u < 1666 := by
  cases c <;> simp only [isConst, constSet, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem ext_iff {u : ℕ} (hu : u < copies) (hl : 1596 ≤ u) : extMask.testBit u = true := by
  unfold copies at hu
  rw [extMask, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.and_eq_true,
    decide_eq_true_eq, decide_eq_true_eq]
  omega

theorem const_or_copy {u : ℕ} (hu : u < size) (c : Bool)
    (h : ¬isConst (!c) u) (h' : ¬isConst c u) : u < copies := by
  rw [const_iff] at h h'
  unfold copies
  unfold size at hu
  cases c <;> simp at h h' <;> omega

theorem empty_and {a b u : ℕ} (h : a &&& b = 0)
    (x : a.testBit u = true) (y : b.testBit u = true) : False := by
  have : (a &&& b).testBit u = true := by rw [Nat.testBit_and, x, y]; rfl
  simp [h] at this

theorem single (c : Bool) {u v : ℕ} (h : isConst c u) (e : Adj c u v)
    (g : isConst c v) : False := by
  have he := getVisit (single_ok c) h
  simp only [beq_iff_eq] at he
  exact empty_and he e g

theorem edge_key {u v : ℕ} {c : Bool} (h : clash c u v) (hu : 1596 ≤ u) :
    (rowC c u &&& rowC c v &&& constSet c = 0) ∧
    (v < 1596 ∨ dir c u &&& dir c v = 0) ∧
    fourOK c (rowC c u &&& rowC c v) = true := by
  have e := getVisit (dirs_ok c hu h.1) ((dir_spec h.1 h.2.1 hu c).mpr h)
  simp only [edgeOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at e
  exact ⟨e.1.1,e.1.2,e.2⟩

theorem pair_key {u v : ℕ} {c : Bool} (h : clash c u v) :
    (rowC c u &&& rowC c v &&& constSet c = 0) ∧
    fourOK c (rowC c u &&& rowC c v) = true := by
  rcases clash_has_extra h with a | b
  · have H := edge_key h a
    exact ⟨H.1,H.2.2⟩
  · rw [Nat.and_comm (rowC c u) (rowC c v)]
    have H := edge_key (clash_symm h) b
    exact ⟨H.1,H.2.2⟩

theorem no_triangle' {u v w : ℕ} {c : Bool} (hu : 1596 ≤ u) (hv : 1596 ≤ v)
    (uv : clash c u v) (vw : clash c v w) (uw : clash c u w) : False := by
  have h := (edge_key uv hu).2.1.resolve_left (Nat.not_lt.mpr hv)
  exact empty_and h ((dir_spec uw.1 uw.2.1 hu c).mpr uw)
    ((dir_spec vw.1 vw.2.1 hv c).mpr vw)

theorem no_triangle {u v w : ℕ} {c : Bool}
    (uv : clash c u v) (vw : clash c v w) (uw : clash c u w) : False := by
  rcases clash_has_extra uv with a | b
  · rcases clash_has_extra vw with b | d
    · exact no_triangle' a b uv vw uw
    · exact no_triangle' a d uw (clash_symm vw) uv
  · rcases clash_has_extra uw with a | d
    · exact no_triangle' a b uv vw uw
    · exact no_triangle' b d vw (clash_symm uw) (clash_symm uv)

theorem four_hit' {c : Bool} {P w x : ℕ} (h : fourOK c P = true)
    (hw : P.testBit w = true) (hx : P.testBit x = true) (he : 1596 ≤ w)
    (wx : clash c w x) : P &&& rowC c w &&& rowC c x ∈ targets c := by
  have ha : (P &&& extMask).testBit w = true := by
    rw [Nat.testBit_and, hw, ext_iff wx.1 he]; rfl
  have hb : (P &&& dir c w).testBit x = true := by
    rw [Nat.testBit_and, hx, (dir_spec wx.1 wx.2.1 he c).mpr wx]; rfl
  have hh := getVisit (getVisit h ha) hb
  exact List.contains_iff_mem.mp hh

theorem four_hit {c : Bool} {u v w x : ℕ} (uv : clash c u v) (wx : clash c w x)
    (uw : Adj c u w) (vw : Adj c v w) (ux : Adj c u x) (vx : Adj c v x) :
    rowC c u &&& rowC c v &&& rowC c w &&& rowC c x ∈ targets c := by
  have hw : (rowC c u &&& rowC c v).testBit w = true := by
    rw [Nat.testBit_and, uw, vw]; rfl
  have hx : (rowC c u &&& rowC c v).testBit x = true := by
    rw [Nat.testBit_and, ux, vx]; rfl
  rcases clash_has_extra wx with a | b
  · exact four_hit' (pair_key uv).2 hw hx a wx
  · rw [Nat.and_assoc, Nat.and_comm (rowC c w) (rowC c x), ← Nat.and_assoc]
    exact four_hit' (pair_key uv).2 hx hw b (clash_symm wx)

end RamseyIncrement.Extension
