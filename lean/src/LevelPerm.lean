import SupplyEnd
import CoverStepDegree

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
open GainLink.Packet GainLink NumberField Finset Reflection Polynomial Read366
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {K : Type} [Field K] [NumberField K] {M : ℕ}

/-- A stabilizer element acts by a permutation of the roots, including
when the polynomial has repeated roots. -/
theorem fixes_perm {A : ℤ} (T : Slots K M) (hf : IsSplittingField ℚ K (enlarged A M)) :
    (fixes T).card ≤ Nat.factorial 26 := by
  let S := (coverQ A).rootSet K
  let f : ↥(fixes T) → Equiv.Perm ↥S := fun g => {
    toFun := fun x => ⟨g.val x.val, rootSet_mapsTo g.val.toAlgHom x.property⟩
    invFun := fun x => ⟨g.val.symm x.val, rootSet_mapsTo g.val.symm.toAlgHom x.property⟩
    left_inv := fun x => Subtype.ext (g.val.symm_apply_apply x.val)
    right_inv := fun x => Subtype.ext (g.val.apply_symm_apply x.val) }
  have hi : Function.Injective f := by
    intro g d he
    apply Subtype.ext
    apply rigid T hf _ _ (mem_filter.mp g.property).2 (mem_filter.mp d.property).2
    intro x hx
    exact congrArg Subtype.val (DFunLike.congr_fun he ⟨x,hx⟩)
  have hs : Fintype.card (↥S) ≤ 26 := by
    rw [Set.fintypeCard_eq_ncard]
    exact ((coverQ A).ncard_rootSet_le K).trans (base_degree A)
  have hx := Fintype.card_le_of_injective f hi
  rw [Fintype.card_coe,Fintype.card_perm] at hx
  exact hx.trans (Nat.factorial_le hs)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
#print axioms fixes_perm
