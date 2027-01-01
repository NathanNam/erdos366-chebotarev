import ExteriorPopulation

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
open GainLink.Packet GainLink NumberField Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {K : Type} [Field K] [NumberField K] {M : ℕ} {D : Mesh}
  {l m k cap : ℕ} {X : ℝ}

open Reflection Polynomial Read366

theorem base_degree (A : ℤ) : (coverQ A).natDegree ≤ 26 := by
  unfold coverQ
  refine natDegree_mul_le.trans (Nat.add_le_add (show _ ≤ 24 from ?_) (show _ ≤ 2 from ?_))
  · refine natDegree_map_le.trans ?_
    unfold coverPoly
    compute_degree!
  · compute_degree!

theorem rigid {A : ℤ} (T : Slots K M) (hf : IsSplittingField ℚ K (enlarged A M))
    (g d : Aut K) (hg : g T.root = T.root) (hd : d T.root = T.root)
    (h : ∀ x ∈ (coverQ A).rootSet K, g x = d x) : g = d := by
  have he : g.toAlgHom = d.toAlgHom := by
    apply AlgHom.ext_of_adjoin_eq_top (IsSplittingField.adjoin_rootSet K (enlarged A M))
    intro x hx
    change g x = d x
    have hn := (mem_rootSet.mp hx).1
    have hz := (mem_rootSet.mp hx).2
    rw [enlarged,map_mul,mul_eq_zero] at hz
    rcases hz with h1|h1
    · exact h x (mem_rootSet.mpr ⟨left_ne_zero_of_mul hn,h1⟩)
    · have hw : x^M = 1 := by simpa [sub_eq_zero] using h1
      let : NeZero M := ⟨T.prime.ne_zero⟩
      obtain ⟨i,_,hi⟩ := T.orderM.eq_pow_of_pow_eq_one hw
      rw [←hi,map_pow,map_pow,hg,hd]
  ext x
  exact DFunLike.congr_fun he x

theorem fixes_bound {A : ℤ} (T : Slots K M) (hf : IsSplittingField ℚ K (enlarged A M)) :
    (fixes T).card ≤ 26^26 := by
  let S := (coverQ A).rootSet K
  let f : ↥(fixes T) → (↥S → ↥S) := fun g x =>
    ⟨g.val x.val,rootSet_mapsTo g.val.toAlgHom x.property⟩
  have hi : Function.Injective f := by
    intro g d he
    apply Subtype.ext
    apply rigid T hf _ _ (mem_filter.mp g.property).2 (mem_filter.mp d.property).2
    intro x hx
    exact congrArg Subtype.val (congrFun he ⟨x,hx⟩)
  have hs : Fintype.card (↥S) ≤ 26 := by
    rw [Set.fintypeCard_eq_ncard]
    exact ((coverQ A).ncard_rootSet_le K).trans (base_degree A)
  have hx := Fintype.card_le_of_injective f hi
  rw [Fintype.card_coe,Fintype.card_fun] at hx
  exact hx.trans ((Nat.pow_le_pow_left hs _).trans (Nat.pow_le_pow_right (by decide) hs))

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
#print axioms base_degree
#print axioms rigid
#print axioms fixes_bound
