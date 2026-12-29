/- Exact induced extension of M(797) by 70 vertices. -/
module
public import Extension.Reduction
public import Extension.Embedding
public import Mathlib.Tactic.IntervalCases
public import Extension.Searches
public import RamseyIncrement.RamseyNumber

@[expose] public section
namespace RamseyIncrement.Extension

theorem duties : ∀ c, Duties c := by
  intro c
  refine ⟨?_,?_⟩
  · intro u h
    rw [const_iff] at h
    cases c
    · change 1644 ≤ u ∧ u < 1655 at h
      obtain ⟨hl,hu⟩ := h
      interval_cases u
      · exact opp_B1_0
      · exact opp_B1_1
      · exact opp_B1_2
      · exact opp_B1_3
      · exact opp_B1_4
      · exact opp_B1_5
      · exact opp_B1_6
      · exact opp_B1_7
      · exact opp_B1_8
      · exact opp_B1_9
      · exact opp_B1_10
    · change 1655 ≤ u ∧ u < 1666 at h
      obtain ⟨hl,hu⟩ := h
      interval_cases u
      · exact opp_R1_0
      · exact opp_R1_1
      · exact opp_R1_2
      · exact opp_R1_3
      · exact opp_R1_4
      · exact opp_R1_5
      · exact opp_R1_6
      · exact opp_R1_7
      · exact opp_R1_8
      · exact opp_R1_9
      · exact opp_R1_10
  · cases c
    · exact List.all_eq_true.mp allB
    · exact List.all_eq_true.mp allR

theorem isRamsey : IsRamseyFree G 12 12 :=
  ⟨project_bound (duties true), project_bound (duties false)⟩

theorem induced_extension :
    ∃ H : SimpleGraph (Fin 1666), IsRamseyFree H 12 12 ∧ Nonempty (R1212.mathon ↪g H) :=
  ⟨G, isRamsey, ⟨includeM⟩⟩

theorem coloring : HasRamseyColoring 1666 12 12 := ⟨G, isRamsey⟩

theorem r1212_lower_bound : 1667 ≤ ramseyNumber 12 12 :=
  ramseyNumber_lower_bound coloring

end RamseyIncrement.Extension

namespace R1212

theorem lower_bound_1667 :
    ∃ G : SimpleGraph (Fin 1666), G.CliqueFree 12 ∧ Gᶜ.CliqueFree 12 :=
  RamseyIncrement.Extension.coloring

end R1212
