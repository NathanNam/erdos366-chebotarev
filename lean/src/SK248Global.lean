import SK243End
import SK200Invariant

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


open OAI.NumberTheory.Transcendence.Arith.Gauge

omit [IsGalois ℚ E] in
/-- Necessity of a nonnegative total logarithmic allowance. The archimedean
normalization is common to all embeddings and the finite terms are exact. -/
theorem global248 (q : FinPlace E → ℕ) {H M : ℝ} (hm : HasMean (scalarCost183 q) M)
    (a : E) (ha : a ≠ 0)
    (hf : ∀ v : FinPlace E, v.abv a ≤ (v.resPrime.val : ℝ)^(q v))
    (harch : ∀ τ : E →ₐ[ℚ] ℂ, ‖τ a‖ ≤ Real.exp H) : 0 ≤ H + M := by
  refine (hasMean_log (P := Place E) a).le ((hasMean_arch H).add hm) ?_
  intro v
  rw [abv_place, Real.log_le_iff_le_exp (v.abv.pos ha)]
  rcases v with w | w
  · rw [arch_eq (by simp), scalarCost183, add_zero]
    change w a ≤ Real.exp H
    rw [← InfinitePlace.norm_embedding_eq]
    exact harch w.embedding.toRatAlgHom
  · have hp : 0 < (w.resPrime.val : ℝ) := by exact_mod_cast w.resPrime.prop.pos
    rw [arch_eq_zero (by simp), zero_add, scalarCost183, Real.exp_nat_mul, Real.exp_log hp]
    exact hf w

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.global248
