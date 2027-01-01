import A13End

namespace Erdos366.Prices.Laws
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- The weighted infinite-place height equals the embedding average of the
logarithmic Frobenius norm. A complex place contributes both embeddings. -/
theorem arch_average {K X : Type} [Field K] [NumberField K] [Finite X] (T : X → K) :
    Price.arch T = (Module.finrank ℚ K : ℝ)⁻¹ *
      ∑ σ : K →+* ℂ, Real.log (Real.sqrt (∑ᶠ x, ‖σ (T x)‖ ^ 2)) := by
  let := Fintype.ofFinite X
  rw [Price.arch, ← Finset.sum_fiberwise Finset.univ InfinitePlace.mk
    (fun σ => Real.log (Real.sqrt (∑ᶠ x, ‖σ (T x)‖ ^ 2))), Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have eq (σ : K →+* ℂ) (h : σ ∈ ({σ | InfinitePlace.mk σ = w} : Finset _)) :
      Real.log (Real.sqrt (∑ᶠ x, ‖σ (T x)‖ ^ 2)) = Real.log (Price.archEu w T) := by
    rw [← (Finset.mem_filter.mp h).2, Price.archEu]
    simp only [finsum_eq_sum_of_fintype, InfinitePlace.apply]
  rw [Finset.sum_congr rfl eq, Finset.sum_const, InfinitePlace.card_filter_mk_eq,
    nsmul_eq_mul, Place.weight, Place.deg_inf, div_eq_mul_inv, mul_comm _ (_ : ℝ)⁻¹, mul_assoc]

end
end Erdos366.Prices.Laws
