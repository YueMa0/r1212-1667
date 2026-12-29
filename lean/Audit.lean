import Extension.Main

/-! Prints the main theorems and the axioms they use, and restates the result in Mathlib's terms. -/

#check R1212.lower_bound_1667
#check RamseyIncrement.Extension.r1212_lower_bound
#check RamseyIncrement.Extension.induced_extension

#print axioms R1212.lower_bound_1667
#print axioms RamseyIncrement.Extension.r1212_lower_bound
#print axioms RamseyIncrement.Extension.induced_extension

example : ∃ G : SimpleGraph (Fin 1666), G.CliqueFree 12 ∧ Gᶜ.CliqueFree 12 :=
  R1212.lower_bound_1667
