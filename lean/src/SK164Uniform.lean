import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos366.Skeleton.Neutral
open MeasureTheory Filter Finset Real
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- Move the rate and constant in front of a finite family of inequalities. -/
theorem old_uniform {ι : Type} [Fintype ι] [Nonempty ι] (P : ι → ℝ → ℝ → Prop)
    (mono : ∀ i a A b B, 0 < b → 0 < A → b ≤ a → A ≤ B → P i a A → P i b B)
    (h : ∀ i, ∃ c C, 0 < c ∧ 0 < C ∧ P i c C) :
    ∃ c C, 0 < c ∧ 0 < C ∧ ∀ i, P i c C := by
  choose c C hc hC H using h
  obtain ⟨s,_,hs⟩ := exists_min_image univ c univ_nonempty
  obtain ⟨u,_,hu⟩ := exists_max_image univ C univ_nonempty
  exact ⟨c s,C u,hc s,hC u,fun i =>
    mono i (c i) (C i) _ _ (hc s) (hC i) (hs i (mem_univ i)) (hu i (mem_univ i)) (H i)⟩

theorem old_rate_mono {c C b B t w : ℝ} (hC : 0 < C) (hbc : b ≤ c)
    (hCB : C ≤ B) (hw : 0 ≤ w) :
    C * (w * exp (-c * √(log t))) ≤ B * (w * exp (-b * √(log t))) := by
  exact mul_le_mul hCB (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hbc) (Real.sqrt_nonneg _))) hw)
    (by positivity) (hC.le.trans hCB)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.old_uniform
#print axioms Erdos366.Skeleton.Neutral.old_rate_mono
