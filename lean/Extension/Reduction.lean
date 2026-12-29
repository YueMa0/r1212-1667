/- The projection bound needs only 22 neighbourhoods and 83 four-vertex masks. -/
module

public import Extension.Witness
public import RamseyIncrement.R1212.PaleyClique

@[expose] public section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

namespace RamseyIncrement.Extension
open R1212 SimpleGraph

structure Duties (c : Bool) : Prop where
  opp : ∀ u, isConst (!c) u → Fast.noClique (rowC c) 11 (rowC c u) = true
  four : ∀ P ∈ targets c, Fast.noClique (rowC c) 8 P = true

def InK (K : Finset ℕ) (a b : ℕ) : Prop := a ∈ K ∧ b ∈ K ∧ a ≠ b

theorem smaller {c : Bool} {K : Finset ℕ} (hK : Search.IsClique (rowC c) K)
    {P k : ℕ} (h : Fast.noClique (rowC c) k P = true) (T : Finset ℕ)
    (inside : ∀ v ∈ K, v ∉ T → P.testBit v = true) : K.card < k + T.card := by
  rw [Fast.search_ok] at h
  have e : (K \ T).card < k := by
    apply Search.noClique_sound (rowC c) k P h
    · exact fun a ha b hb => hK a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).1
    · exact fun a ha => inside a (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp ha).2
  have z : K.card ≤ (K \ T).card + T.card := Finset.card_le_card_sdiff_add_card
  omega

theorem opp_out {c : Bool} (H : Duties c) {K : Finset ℕ} (hK : Search.IsClique (rowC c) K)
    (card : K.card = 12) {u : ℕ} (hu : u ∈ K) : ¬ isConst (!c) u := by
  intro hb
  have e := smaller hK (H.opp u hb) {u} (by
    intro v hv hn
    exact hK u hu v hv fun he => hn (he ▸ Finset.mem_singleton_self u))
  simp [card] at e

theorem no_four {c : Bool} (H : Duties c) {K : Finset ℕ} (hK : Search.IsClique (rowC c) K)
    (card : K.card = 12) {u v w x : ℕ} (hu : u ∈ K) (hv : v ∈ K) (hw : w ∈ K) (hx : x ∈ K)
    (uv : clash c u v) (wx : clash c w x)
    (uw : u ≠ w) (vw : v ≠ w) (ux : u ≠ x) (vx : v ≠ x) : False := by
  have hit := four_hit uv wx (hK u hu w hw uw) (hK v hv w hw vw)
    (hK u hu x hx ux) (hK v hv x hx vx)
  have e := smaller hK (H.four _ hit) {u,v,w,x} (by
    intro y hy hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp only [Nat.testBit_and, hK u hu y hy (Ne.symm hn.1), hK v hv y hy (Ne.symm hn.2.1),
      hK w hw y hy (Ne.symm hn.2.2.1), hK x hx y hy (Ne.symm hn.2.2.2), Bool.and_self])
  have a := Finset.card_insert_le u ({v,w,x} : Finset ℕ)
  have b := Finset.card_insert_le v ({w,x} : Finset ℕ)
  have d := Finset.card_insert_le w ({x} : Finset ℕ)
  rw [Finset.card_singleton] at d
  omega

theorem clean {c : Bool} (H : Duties c) {K : Finset ℕ} (hK : Search.IsClique (rowC c) K)
    (card : K.card = 12) (hbound : ∀ a ∈ K, a < size) :
    ∃ S : Finset ℕ, 11 ≤ S.card ∧
       (∀ u ∈ S, ∀ v ∈ S, u ≠ v → (colG c mathon).Adj (vertex u) (vertex v)) := by
  let bad := fun u v => u ∈ K ∧ v ∈ K ∧ clash c u v
  have hb : ∀ u < size, ∀ v < size, bad u v → bad v u :=
    fun _ _ _ _ h => ⟨h.2.1, h.1, clash_symm h.2.2⟩
  have h1 : ∀ u < size, ∀ v, isConst c u → InK K u v → isConst c v → False :=
    fun u _ v hu h hv => single c hu (hK u h.1 v h.2.1 h.2.2) hv
  have h2 : ∀ f < size, ∀ u < size, ∀ v,
      isConst c f → InK K f u → InK K f v → bad u v → False := by
    intro f _ u _ v hf fu fv uv
    have e : (rowC c u &&& rowC c v).testBit f = true := by
      rw [Nat.testBit_and, hK u uv.1 f fu.1 (Ne.symm fu.2.2),
        hK v uv.2.1 f fv.1 (Ne.symm fv.2.2)]
      rfl
    exact empty_and (pair_key uv.2.2).1 e hf
  have h3 : ∀ u < size, ∀ v < size, ∀ w, bad u v → bad v w → bad u w → False :=
    fun _ _ _ _ _ uv vw uw => no_triangle uv.2.2 vw.2.2 uw.2.2
  have h4 : ∀ u < size, ∀ v < size, ∀ w < size, ∀ x,
      bad u v → InK K u w → InK K v w → InK K u x → InK K v x → bad w x → False :=
    fun _ _ _ _ _ _ _ uv uw vw ux vx wx =>
      no_four H hK card uv.1 uv.2.1 wx.1 wx.2.1 uv.2.2 wx.2.2 uw.2.2 vw.2.2 ux.2.2 vx.2.2
  obtain ⟨S, sub, count, free, good⟩ := R1658.defect_le_one hb h1 h2 h3 h4 K hbound
    (fun _ a _ b d => ⟨a,b,d⟩)
  refine ⟨S, by omega, ?_⟩
  have copy : ∀ u ∈ S, u < copies := fun u h =>
    const_or_copy (hbound u (sub h)) c (opp_out H hK card (sub h)) (free u h)
  intro u hu v hv ne
  by_contra ht
  exact good u hu v hv ne ⟨sub hu,sub hv,copy u hu,copy v hv,hK u (sub hu) v (sub hv) ne,ht⟩

theorem project_bound {c : Bool} (H : Duties c) : (colG c G).CliqueFree 12 := by
  classical
  intro Q hQ
  let K := Q.image Fin.val
  have hk : K.card = 12 := (Finset.card_image_of_injective Q Fin.val_injective).trans hQ.2
  have bound : ∀ x ∈ K, x < size := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    exact a.isLt
  have hK : Search.IsClique (rowC c) K := by
    intro x hx y hy hne
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    exact (G_col c a b).mp (hQ.1 ha hb (fun e => hne (congrArg Fin.val e)))
  obtain ⟨S, hs, hproj⟩ := clean H hK hk bound
  have hinj : Set.InjOn vertex S := by
    intro x hx y hy h
    by_contra hn
    exact (colG c mathon).ne_of_adj (hproj x hx y hy hn) h
  have hcl : (colG c mathon).IsClique (S.image vertex) := by
    intro u hu v hv ne
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
    exact hproj x hx y hy (fun he => ne (congrArg vertex he))
  have hc : 11 ≤ (S.image vertex).card := (Finset.card_image_of_injOn hinj).symm ▸ hs
  obtain ⟨T,ht,ct⟩ := Finset.exists_subset_card_eq hc
  have hm : (colG c mathon).CliqueFree 11 := by
    have h := mathon_isRamseyFree paley_cliqueFree
    cases c
    · exact h.2
    · exact h.1
  exact hm T ⟨hcl.subset (Finset.coe_subset.mpr ht),ct⟩

end RamseyIncrement.Extension
