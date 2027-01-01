import LevelPerm
import MarkPhase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
open GainLink.Packet GainLink NumberField Finset Reflection Polynomial Read366
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {K : Type} [Field K] [NumberField K] {M : ℕ}

/-- The stabilizer embeds in the set of rational embeddings of the
original cover field, even if adjoining roots of unity adds no degree. -/
theorem fixes_cover {A : ℤ} (T : Slots K M) (hf : IsSplittingField ℚ K (enlarged A M))
    {E : Type} [Field E] [NumberField E] (he : InCoverField A E) :
    (fixes T).card ≤ Module.finrank ℚ E := by
  let _ : IsSplittingField ℚ E (coverQ A) := he
  have hs := IsSplittingField.splits K (enlarged A M)
  have hne : (enlarged A M).map (algebraMap ℚ K) ≠ 0 := by
    intro h
    have hv := congrArg (eval (0:K)) h
    norm_num [enlarged,coverQ,coverPoly,eval_ofNat,zero_pow T.prime.ne_zero] at hv
  let e : E →ₐ[ℚ] K := IsSplittingField.lift E (coverQ A) (hs.of_dvd hne
    (by rw [enlarged,Polynomial.map_mul]; exact dvd_mul_right _ _))
  let f : ↥(fixes T) → (E →ₐ[ℚ] K) := fun g => g.val.toAlgHom.comp e
  have hi : Function.Injective f := by
    intro g d h
    apply Subtype.ext
    apply rigid T hf _ _ (mem_filter.mp g.property).2 (mem_filter.mp d.property).2
    intro x hx
    have hr : x ∈ e.range := by
      rw [← IsSplittingField.adjoin_rootSet_eq_range E (coverQ A) e]
      exact Algebra.subset_adjoin hx
    obtain ⟨y,rfl⟩ := hr
    exact DFunLike.congr_fun h y
  have hx := Nat.card_le_card_of_injective f hi
  rw [Nat.card_eq_fintype_card (α := ↥(fixes T)),Fintype.card_coe] at hx
  exact hx.trans (card_algHom_le_finrank ℚ E K)

/-- For the range in the application, use the sharper count of
automorphisms of the original field via the common square-root sign. -/
theorem fixes_2592 {A : ℤ} (T : Slots K M) (hf : IsSplittingField ℚ K (enlarged A M))
    (hA : A ≤ -(2^60)) (R : Idx → ℂ)
    (hR : ∀ z : ℂ, Read366.evalInt z (coverPoly A) = ∏ i, (z-R i))
    {ζ : ℂ} (hζ : ζ^2+ζ+1=0) (i : Idx) : (fixes T).card ≤ 2592 := by
  obtain ⟨E,fe,ne,ge,e,Z,U,hE,hZ,hU⟩ := cover_numberField A R hR ζ hζ
  have hz : Z^2+Z+1=0 := e.injective (by simpa [hZ] using hζ)
  have hu : FullPoly (A:E) (U i) = 0 := by
    have h := hR (R i)
    rw [evalCover,Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)] at h
    exact e.injective (by simpa [FullPoly,map_ofNat,hU] using h)
  exact (fixes_cover T hf hE).trans (Mark24.cover_field_2592 hA hE hu hz)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
#print axioms fixes_cover
#print axioms fixes_2592
