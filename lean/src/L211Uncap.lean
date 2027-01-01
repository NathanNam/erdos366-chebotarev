import B211Assemble

namespace Erdos366.Prices.LocalCost

open OAI.NumberTheory.Transcendence.Arith
open Erdos366.Prices.Laws Erdos366.Prices.Torus
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
local notation "Qbar" => AlgebraicClosure ℚ

/-- A common cap is removed first on each finite set of rational primes.
The prime sum then converges by the uniform finite-sum bound. -/
theorem uncap {ρ : PairLaws Qbar} {t : ℝ} (ht : 0 < t)
    (f : ∀ v : FinPlace ℚ, LocalPair Qbar v t → ℝ)
    (hf : ∀ v, Integrable (f v) (induced ρ ht v : Measure (LocalPair Qbar v t)))
    (hn : ∀ v, ∀ᵐ q ∂(induced ρ ht v : Measure (LocalPair Qbar v t)), 0 ≤ f v q)
    {B : ℝ} (h : ∀ (S : Finset Nat.Primes) (M : ℝ), 0 ≤ M →
      (∑ p ∈ S, ∫ q, min (f (primeIndex.symm p) q) M
        ∂(induced ρ ht (primeIndex.symm p) : Measure _)) ≤ B) :
    LossBound ρ ht f (B / t) := by
  let g (v : FinPlace ℚ) := ∫ q, f v q ∂(induced ρ ht v : Measure (LocalPair Qbar v t))
  let cap (v : FinPlace ℚ) (n : ℕ) :=
    ∫ q, min (f v q) (n : ℝ) ∂(induced ρ ht v : Measure (LocalPair Qbar v t))
  have hlim (v : FinPlace ℚ) : Tendsto (cap v) atTop (𝓝 (g v)) := by
    refine tendsto_integral_of_dominated_convergence
      (F := fun (n : ℕ) q => min (f v q) (n : ℝ)) (f := f v) (f v) ?_ (hf v) ?_ ?_
    · intro n
      exact (hf v).aestronglyMeasurable.inf (aestronglyMeasurable_const (b := (n : ℝ)))
    · intro n
      filter_upwards [hn v] with q hq
      rw [Real.norm_of_nonneg (le_min hq (Nat.cast_nonneg n))]
      exact min_le_left _ _
    · refine ae_of_all _ fun q => tendsto_nhds_of_eventually_eq ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f v q))]
        with n hn'
      exact min_eq_left hn'
  have hsum (s : Finset (FinPlace ℚ)) : ∑ v ∈ s, g v ≤ B := by
    refine le_of_tendsto (tendsto_finsetSum (f := cap) s (fun v _ => hlim v)) ?_
    refine Eventually.of_forall fun n => ?_
    have hb := h (s.image primeIndex) (n : ℝ) (Nat.cast_nonneg n)
    rw [Finset.sum_image primeIndex.injective.injOn] at hb
    change (∑ v ∈ s, cap (primeIndex.symm (primeIndex v)) n) ≤ B at hb
    simpa only [Equiv.symm_apply_apply] using hb
  have hg : 0 ≤ g := fun v => integral_nonneg_of_ae (hn v)
  refine ⟨hf, summable_of_sum_le hg hsum, ?_⟩
  rw [mul_div_cancel₀ _ ht.ne']
  exact Real.tsum_le_of_sum_le hg hsum

end
end Erdos366.Prices.LocalCost
