module
public import Extension.Engine
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 500000
set_option exponentiation.threshold 3000
namespace RamseyIncrement.Extension.Fast
open R1212
variable (row : ℕ → ℕ)

/-- One bisection of the interval known to contain the binary logarithm. -/
theorem jump_ok {x : ℕ} (hx : x ≠ 0) (d : ℕ) {a : ℕ}
    (h : a ≤ x.log2 ∧ x.log2 < a + 2*d) :
    jump x a d ≤ x.log2 ∧ x.log2 < jump x a d + d := by
  unfold jump
  split
  · rename_i hlt
    have := (Nat.log2_lt hx).mpr hlt
    omega
  · rename_i hn
    have := (Nat.le_log2 hx).mpr (Nat.le_of_not_lt hn)
    omega

theorem ilog_ok (x : ℕ) : ilog x = x.log2 := by
  by_cases hx : x = 0
  · subst x; decide +kernel
  unfold ilog
  split
  · rename_i h
    have h11 : 0 ≤ x.log2 ∧ x.log2 < 0 + 2*1024 :=
      ⟨Nat.zero_le _, (Nat.log2_lt hx).mpr h⟩
    have h10 := jump_ok hx 1024 h11
    have h9 := jump_ok hx 512 h10
    have h8 := jump_ok hx 256 h9
    have h7 := jump_ok hx 128 h8
    have h6 := jump_ok hx 64 h7
    have h5 := jump_ok hx 32 h6
    have h4 := jump_ok hx 16 h5
    have h3 := jump_ok hx 8 h4
    have h2 := jump_ok hx 4 h3
    have h1 := jump_ok hx 2 h2
    have h0 := jump_ok hx 1 h1
    exact Nat.le_antisymm h0.1 (Nat.le_of_lt_succ h0.2)
  · rfl

theorem greedy_ok : greedy row = Search.greedy row := by
  funext f Q S
  induction f generalizing Q S with
  | zero => rfl
  | succ f ih => simp only [greedy, Search.greedy, ilog_ok, ih]

theorem colour_ok : colourUnion row = Search.colourUnion row := by
  funext c U L
  induction c generalizing U L with
  | zero => rfl
  | succ c ih => simp only [colourUnion, Search.colourUnion, greedy_ok, ih]

theorem loop_ok (p : ℕ → Bool) : loopBits row p = Search.loopBits row p := by
  funext f R B
  induction f generalizing R B with
  | zero => rfl
  | succ f ih => simp only [loopBits, Search.loopBits, ilog_ok, ih]

theorem search_ok : noClique row = Search.noClique row := by
  funext t
  induction t with
  | zero => funext P; rfl
  | succ t ih =>
    funext P
    simp only [noClique, Search.noClique, colour_ok, loop_ok, ih]

theorem args_ok : branchArgs row = Search.branchArgs row := by
  funext f R B
  induction f generalizing R B with
  | zero => rfl
  | succ f ih => simp only [branchArgs, Search.branchArgs, ilog_ok, ih]

/-- Check the children separately to keep the kernel cache bounded. -/
theorem split_search (t P : ℕ)
    (hloop : loopBits row (fun _ ↦ true) 256 P (P ^^^ (P &&& colourUnion row t P 0)) = true)
    (hall : ∀ x ∈ branchArgs row 256 P (P ^^^ (P &&& colourUnion row t P 0)),
      noClique row t x = true) : noClique row (t+1) P = true := by
  rw [loop_ok, colour_ok] at hloop
  rw [args_ok, colour_ok, search_ok] at hall
  rw [search_ok]
  exact Search.noClique_succ_of row t P hloop hall

end RamseyIncrement.Extension.Fast

namespace RamseyIncrement.Extension.Fast

def children (row : ℕ → ℕ) (t P : ℕ) : List ℕ :=
  branchArgs row 256 P (P ^^^ (P &&& colourUnion row t P 0))

theorem join_children (row : ℕ → ℕ) (t P : ℕ) (L : List ℕ)
    (hloop : loopBits row (fun _ ↦ true) 256 P (P ^^^ (P &&& colourUnion row t P 0)) = true)
    (heq : children row t P = L)
    (hall : L.all (noClique row t) = true) :
    noClique row (t+1) P = true := by
  apply split_search row t P hloop
  rw [← heq] at hall
  exact List.all_eq_true.mp hall

end RamseyIncrement.Extension.Fast
