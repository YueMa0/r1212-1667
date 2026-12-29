/- Actual row colours and projection to the Mathon graph. -/
module
public import Extension.Geometry
public import Extension.Old
public import Extension.Exceptions

@[expose] public section
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 3000

namespace RamseyIncrement.Extension
open R1212 SimpleGraph

def colG {V : Type*} : Bool → SimpleGraph V → SimpleGraph V
  | true, G => G
  | false, G => Gᶜ

theorem colG_spec {V : Type*} (c : Bool) (G : SimpleGraph V) (x y : V) :
    (colG c G).Adj x y ↔ x ≠ y ∧ (G.Adj x y ↔ c = true) := by
  cases c
  · show Gᶜ.Adj x y ↔ _
    rw [compl_adj]
    simp
  · exact ⟨fun h => ⟨G.ne_of_adj h, iff_of_true h rfl⟩, fun h => h.2.2 rfl⟩

def Adj (c : Bool) (u v : ℕ) : Prop := (rowC c u).testBit v = true
def vertex (u : ℕ) : MV := mv (vt u)

def clash (c : Bool) (u v : ℕ) : Prop :=
  u < copies ∧ v < copies ∧ Adj c u v ∧ ¬ (colG c mathon).Adj (vertex u) (vertex v)

theorem diag {u : ℕ} (hu : u < size) : (rowR u).testBit u = false := by
  simpa using getLT diag_ok hu

theorem red_symm {u v : ℕ} (hu : u < size) (hv : v < size) :
    (rowR u).testBit v = (rowR v).testBit u := by
  by_cases h : 1596 ≤ u
  · have e := getLT (sym_extra h hu) hv
    simpa only [beq_iff_eq] using e
  by_cases g : 1596 ≤ v
  · have e := getLT (sym_extra g hv) hu
    symm
    simpa only [beq_iff_eq] using e
  have ha := Nat.lt_of_not_le h
  have hb := Nat.lt_of_not_le g
  apply Bool.eq_iff_iff.mpr
  rw [base_spec ha hb, base_spec hb ha]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

theorem adj_spec {u v : ℕ} (c : Bool) (hu : u < size) (hv : v < size) :
    Adj c u v ↔ u ≠ v ∧ ((rowR u).testBit v = true ↔ c = true) := by
  have f : fullMask = 2^size-1 := by decide +kernel
  cases c
  · simp only [Adj, rowC, Bool.false_eq_true, ↓reduceIte, f, Nat.testBit_xor,
      Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one, decide_eq_true hv]
    by_cases he : u = v
    · subst v; simp [diag hu]
    · simp [he]
  · by_cases he : u = v
    · subst v; simp [Adj, rowC, diag hu]
    · simp [Adj, rowC, he]

theorem adj_symm {u v : ℕ} {c : Bool} (hu : u < size) (hv : v < size)
    (h : Adj c u v) : Adj c v u := by
  rw [adj_spec c hu hv, red_symm hu hv] at h
  exact (adj_spec c hv hu).mpr ⟨Ne.symm h.1,h.2⟩

theorem under {u : ℕ} (hu : u < copies) : u < size :=
  lt_trans hu (by decide +kernel : copies < size)

theorem clash_symm {u v : ℕ} {c : Bool} (h : clash c u v) : clash c v u :=
  ⟨h.2.1, h.1, adj_symm (under h.1) (under h.2.1) h.2.2.1,
    fun z => h.2.2.2 z.symm⟩

theorem vt_old {u : ℕ} (hu : u < 1596) : vt u = u := by simp [vt, hu]

theorem vt_lt {u : ℕ} (hu : u < copies) : vt u < 1596 := by
  unfold copies at hu
  by_cases h : u < 1596
  · rwa [vt_old h]
  have hv := getLT vt_ok (i:=u-1596) (by omega)
  rwa [Nat.add_sub_of_le (by omega : 1596 ≤ u), decide_eq_true_eq] at hv

theorem tail_formula {u v : ℕ} (hu : u < copies) (hv : v < copies)
    (h : 1596 ≤ u) (g : 1596 ≤ v) :
    (idealTail u).testBit (v-1596) = (rowR (vt u)).testBit (vt v) ∧
    (repeats u).testBit (v-1596) = decide (vt u = vt v) := by
  unfold copies at hu hv
  have ht := getLT (getLT tail_ok (i:=u-1596) (by omega)) (i:=v-1596) (by omega)
  simp only [Nat.add_sub_of_le h, Nat.add_sub_of_le g, checkTail, Bool.and_eq_true, beq_iff_eq] at ht
  exact ht

theorem template_row {u v : ℕ} (hu : u < copies) (hv : v < copies) (h : 1596 ≤ u) :
    (templateR u).testBit v = (rowR (vt u)).testBit (vt v) ∧
    (duplicateMask u).testBit v = decide (vt u = vt v) := by
  simp only [templateR, duplicateMask, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
    vMask, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
  by_cases hv' : v < 1596
  · simp [hv', Nat.not_le.mpr hv', vt_old hv']
  · have g := Nat.le_of_not_lt hv'
    have hne : vt u ≠ v := by have := vt_lt hu; omega
    simpa [hv', g, hne] using tail_formula hu hv h g

theorem tmpl_spec {u v : ℕ} (hu : u < copies) (hv : v < copies)
    (h : 1596 ≤ u) (c : Bool) :
    (template c u).testBit v = true ↔ (colG c mathon).Adj (vertex u) (vertex v) := by
  obtain ⟨ht,hd⟩ := template_row hu hv h
  cases c
  · have he : vertex u = vertex v ↔ vt u = vt v :=
      ⟨mv_inj (vt_lt hu) (vt_lt hv), congrArg mv⟩
    have hr : (templateR u).testBit v = true ↔ mathon.Adj (vertex u) (vertex v) :=
      ht ▸ base_spec (vt_lt hu) (vt_lt hv)
    have hc : (copyMask).testBit v = true := by
      rw [copyMask, Nat.testBit_two_pow_sub_one, decide_eq_true (show v < 1644 from hv)]
    simp only [template, Bool.false_eq_true, ↓reduceIte, Nat.testBit_xor, hc, hd, colG_spec]
    by_cases hE : vertex u = vertex v
    · have hn : (templateR u).testBit v ≠ true :=
        fun x => (mathon.ne_of_adj (hr.mp x)) hE
      simp [he.mp hE, hE, Bool.eq_false_iff.mpr hn]
    · have hn := mt he.mpr hE
      simp [hn, hE]
      rw [Bool.eq_false_iff]
      exact not_congr hr
  · change (templateR u).testBit v = true ↔ mathon.Adj _ _
    rw [ht]
    exact base_spec (vt_lt hu) (vt_lt hv)

theorem dir_spec {u v : ℕ} (hu : u < copies) (hv : v < copies)
    (h : 1596 ≤ u) (c : Bool) : (dir c u).testBit v = true ↔ clash c u v := by
  rw [dir, R1212.Search.testBit_clear, Nat.testBit_and, copyMask,
    Nat.testBit_two_pow_sub_one, decide_eq_true (show v < 1644 from hv), Bool.and_true,
    Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
  change (Adj c u v ∧ ¬ (template c u).testBit v = true) ↔ _
  rw [tmpl_spec hu hv h c, clash, and_iff_right hu, and_iff_right hv]

theorem clash_has_extra {u v : ℕ} {c : Bool} (h : clash c u v) : 1596 ≤ u ∨ 1596 ≤ v := by
  by_contra! he
  obtain ⟨hu,hv⟩ := he
  have ha := (adj_spec c (under h.1) (under h.2.1)).mp h.2.2.1
  apply h.2.2.2
  rw [colG_spec, vertex, vertex, vt_old hu, vt_old hv, ← base_spec hu hv]
  exact ⟨fun e => ha.1 (mv_inj hu hv e), ha.2⟩

/-- The extension is a simple graph in the standard library's representation. -/
def G : SimpleGraph (Fin size) where
  Adj u v := (rowR u.val).testBit v.val = true
  symm := ⟨fun u v e => (red_symm u.isLt v.isLt) ▸ e⟩
  loopless := ⟨fun u e => by rw [diag u.isLt] at e; contradiction⟩

theorem G_col (c : Bool) (u v : Fin size) :
    (colG c G).Adj u v ↔ Adj c u.val v.val := by
  rw [colG_spec, adj_spec c u.isLt v.isLt]
  simp only [ne_eq, Fin.val_inj]
  rfl

end RamseyIncrement.Extension
