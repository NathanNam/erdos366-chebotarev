import C211Low

namespace Erdos366.Prices.Cut
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Erdos366.Prices.Interp Erdos366.Prices.Torus
open Filter Topology
noncomputable section
set_option autoImplicit false

/-- At a common degree bound the two Gauss errors and the cost of
adding the discarded terms fit in any fixed positive cut margin.
For the latter cost use the one-variable binomial bound exactly. -/
theorem eventually_margin (s : Finset Plane) (D k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ 2 * overhead s D k n < δ ∧
      n * (overhead s D k n + overhead s D (k+1) n) +
        circleWidth s * Real.log ((n * D + 1 : ℕ) : ℝ) < n * δ := by
  have he (d : ℕ) : Tendsto (overhead s D d) atTop (𝓝 0) :=
    error_zero (circleWidth s) D d
  have ht : Tendsto (fun n => 2 * overhead s D k n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (he k).const_mul 2
  have hs : Tendsto (fun n => overhead s D k n + overhead s D (k+1) n +
      overhead s D 1 n) atTop (𝓝 0) := by
    simpa only [add_zero] using ((he k).add (he (k+1))).add (he 1)
  filter_upwards [eventually_gt_atTop 0, ht.eventually (gt_mem_nhds hδ),
    hs.eventually (gt_mem_nhds hδ)] with n hn h1 h2
  refine ⟨hn, h1, ?_⟩
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have eq : (n : ℝ) * overhead s D 1 n =
      circleWidth s * Real.log ((n * D + 1 : ℕ) : ℝ) := by
    rw [overhead, Nat.choose_one_right, ← mul_assoc, mul_div_cancel₀ _ hp.ne']
  rw [← eq, ← mul_add]
  exact mul_lt_mul_of_pos_left h2 hp

end
end Erdos366.Prices.Cut
