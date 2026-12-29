/- An explicit embedding into the first 1596 vertices. -/
module
public import Extension.Projection
@[expose] public section

namespace RamseyIncrement.Extension
open R1212

def old (i : Fin 1596) := mv i.val

theorem old_injective : Function.Injective old :=
  fun i j e => Fin.ext <| mv_inj i.isLt j.isLt e

theorem old_surjective : Function.Surjective old := by
  exact ((Fintype.bijective_iff_injective_and_card old).mpr
    ⟨old_injective, by rw [Fintype.card_fin, card_MV]⟩).2

noncomputable def address : Fin 1596 ≃ MV :=
  Equiv.ofBijective old ⟨old_injective,old_surjective⟩

/-- The initial 1596 vertices agree with M(797) in its natural order. -/
theorem induced_M (i j : Fin 1596) :
    G.Adj (i.castLE (by decide)) (j.castLE (by decide)) ↔
    mathon.Adj (address i) (address j) :=
  base_spec i.isLt j.isLt

noncomputable def includeM : mathon ↪g G where
  toFun x := (address.symm x).castLE (by decide)
  inj' := by
    intro a b h
    exact address.symm.injective (Fin.ext (congrArg (fun i : Fin size => i.val) h))
  map_rel_iff' := by
    intro a b
    simpa using induced_M (address.symm a) (address.symm b)

end RamseyIncrement.Extension
