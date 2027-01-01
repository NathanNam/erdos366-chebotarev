import SK181PairStates
import OAI.NumberTheory.Beal.Gauss.Core
import OAI.NumberTheory.Transcendence.Arith.Adelic.Defs

namespace Erdos366.Skeleton.Neutral
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Prices.Laws
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
local notation "Qbar" => AlgebraicClosure ℚ


open scoped BigOperators
open NumberField

variable {K X : Type} [Field K] [NumberField K] [Fintype X]

/-- As in Gauss.Descent, adjoin the tensor entries to the embedded
coefficient field. Restriction to this field preserves the given embedding. -/
theorem field196 (i : K →+* Qbar) (T : X → Qbar) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F)
      (j : K →+* F) (k : F →+* Qbar) (U : X → F), i = k.comp j ∧ T = k ∘ U := by
  let := i.toAlgebra
  let F := IntermediateField.adjoin K (Set.range T)
  have : FiniteDimensional K F := IntermediateField.finiteDimensional_adjoin
    (fun y _ => (Algebra.IsIntegral.isIntegral (R := ℚ) y).tower_top)
  exact ⟨F, inferInstance, NumberField.of_module_finite K _, algebraMap K F,
    F.val.toRingHom, fun x => ⟨T x, IntermediateField.subset_adjoin _ _ ⟨x,rfl⟩⟩, rfl,rfl⟩

/-- Control the actual height in the selected law's budget, with its own
choice of coefficient field, by the Gauss system's archimedean allowance. -/
theorem descent196 (i : K →+* Qbar) (L : Layout Plane X) {T : X → Qbar}
    (hn : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x)) {M : (K →+* ℂ) → ℝ}
    (ha : Gauss.Arch i T M) :
    hInfinity (⟨X, inferInstance, L, T, hn, hi⟩ : Laws.Test Qbar) ≤ 𝔼 σ, M σ := by
  obtain ⟨F,_,_,j,k,U,rfl,rfl⟩ := field196 i T
  have hn' : U ≠ 0 := by rintro rfl; exact hn (funext fun _ => map_zero k)
  have hi' (x) := (isIntegral_algHom_iff k.toIntAlgHom k.injective (x := U x)).mp (hi x)
  let R : Laws.Test F := ⟨X,inferInstance,L,U,hn',hi'⟩
  change hInfinity (liftTest k R) ≤ _
  rw [← Emb.expect_comp j, Finset.expect_eq_sum_div_card, Finset.card_univ,
    Embeddings.card, div_eq_inv_mul]
  refine Torus.height_average k R (fun τ => M (τ.comp j)) ?_
  intro τ
  obtain ⟨σ,rfl⟩ := Emb.exists_comp_eq k τ
  rw [finsum_eq_sum_of_fintype, two_mul, Real.exp_add, ← sq]
  refine le_trans ?_ (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (ha σ) 2)
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun y => ‖σ ((k ∘ U) y)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ x)) (norm_nonneg (σ (k (U x))))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.field196
#print axioms Erdos366.Skeleton.Neutral.descent196
