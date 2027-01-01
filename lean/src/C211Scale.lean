import C211LowLimit

namespace Erdos366.Prices.Cut
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Erdos366.Prices.Interp Erdos366.Prices.Laws
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Erdos366.Prices.Torus

variable {K A X ν I : Type} [Field K] [Field A]
variable {G : Functional circleWidth (trivAV A)} {L : Layout Plane X}
variable {H : Family ν A} {J : Family (Option ν) A}
variable {n D : ℕ} {d : ν →₀ ℕ} {w : ν → ℝ} {s : Finset Plane}
variable {t C δ M : ℝ} {c : I → ℝ} {u : I → Option ν → ℝ}

def overheadAux (t : ℝ) (D n : ℕ) : ℝ :=
  t / n * Real.log ((n * D + 1 : ℕ) : ℝ)

theorem aux_zero (t : ℝ) (D : ℕ) :
    Tendsto (overheadAux t D) atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => t / n * Real.log ((n * D + 1 : ℕ) : ℝ)) atTop (𝓝 0)
  simpa only [Nat.choose_one_right] using error_zero t D 1

variable [Fintype I]

theorem normalized (ht : 0 < t) (hn : 0 < n) (m : I → ℝ)
    {r : ℝ} (hr : 0 < r)
    (hb : r ≤ ((n * D + 1 : ℕ) : ℝ) * Real.exp (n * (M + ∑ j, (m j / t) * (c j - C + δ)))) :
    t / n * Real.log r ≤ t*M + (∑ j, m j * (c j - C)) + δ * (∑ j, m j) + overheadAux t D n := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hc : (0 : ℝ) < ((n * D + 1 : ℕ) : ℝ) := by positivity
  apply (mul_le_mul_of_nonneg_left (Real.log_le_log hr hb)
    (div_nonneg ht.le hn'.le)).trans_eq
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp, mul_add,
    ← mul_assoc, div_mul_cancel₀ _ hn'.ne']
  have he : t * (∑ j, (m j / t) * (c j - C + δ)) =
      (∑ j, m j * (c j - C)) + δ * (∑ j, m j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← mul_assoc, mul_div_cancel₀ _ ht.ne']
    ring
  rw [mul_add t, he, overheadAux]
  ring


end
end Erdos366.Prices.Cut
