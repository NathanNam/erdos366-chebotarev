import SK254End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open scoped BigOperators

/-- For a cost determined by the absolute values of the base-field
coordinates, the extension-place weights recover the base embedding
average. A common constant is paid once. -/
theorem places257 {K F : Type} [Field K] [Field F] [NumberField K] [NumberField F]
    (i : K →+* F) (f : (K →+* ℂ) → ℝ)
    (hf : ∀ τ σ : K →+* ℂ, (∀ x, ‖τ x‖ = ‖σ x‖) → f τ = f σ) (a : ℝ) :
    (∑ v : InfinitePlace F, (Place.inf v).weight * (f (v.embedding.comp i) + a)) =
      (𝔼 φ : K →+* ℂ, f φ) + a := by
  simp only [mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, Place.sum_weight_inf, one_mul]
  refine congrArg (· + a) ?_
  let g := fun v : InfinitePlace F => f (v.embedding.comp i)
  have hv : (𝔼 τ : F →+* ℂ, g (.mk τ)) = ∑ v, (Place.inf v).weight * g v := by
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Embeddings.card,
      ← Finset.sum_fiberwise' _ InfinitePlace.mk, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_const, InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
    exact mul_div_right_comm _ _ _
  apply hv.symm.trans
  rw [← Emb.expect_comp i]
  refine Finset.expect_congr rfl fun τ _ => hf _ _ fun x => ?_
  rw [RingHom.comp_apply, InfinitePlace.norm_embedding_eq]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.places257
