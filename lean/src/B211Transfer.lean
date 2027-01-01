import B211Glue

namespace Erdos366.Prices.Other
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
open Erdos366.Prices.Cut Erdos366.Prices.Approx NumberField
open OAI.NumberTheory.Transcendence.Arith.Gauge

variable {K X ν Y I : Type} [Field K] [NumberField K]
variable {n D a : ℕ} {t δ E F : ℝ}

/-- Transfer an estimate through an exponentially small error. The
factor two accounts for adding the perturbation to the residual norm. -/
theorem transfer {W R : Y → K} [Fintype Y] (v : InfinitePlace K)
    (hn : 0 < n) (ht : 0 < t) (hw : W ≠ 0) (hr : R ≠ 0)
    (he : placeNorm (.inf v) (W - R) ≤ Real.exp (-E * n))
    {g : ℝ} (hg : -t * E ≤ g)
    (hb : R ≠ 0 → t / n * Real.log (placeNorm (.inf v) R) ≤ g) :
    t / n * Real.log (placeNorm (.inf v) W) ≤ g + t / n * Real.log 2 := by
  let b := max (placeNorm (.inf v) R) (Real.exp (-E * n))
  have hp : 0 < b := lt_of_lt_of_le (Real.exp_pos _) (le_max_right ..)
  have hs := (place_seminorm (.inf v)).add_le (W-R) R
  rw [sub_add_cancel] at hs
  have hu : placeNorm (.inf v) W ≤ 2*b := by
    rw [two_mul]
    exact hs.trans (add_le_add (he.trans (le_max_right ..)) (le_max_left ..))
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hl : t / n * Real.log b ≤ g := by
    rcases le_total (Real.exp (-E * n)) (placeNorm (.inf v) R) with h|h
    · simpa only [b,max_eq_left h] using hb hr
    · dsimp [b]
      rw [max_eq_right h,Real.log_exp]
      exact (show t / n * (-E * n) = -t * E by field_simp).trans_le hg
  refine (mul_le_mul_of_nonneg_left (Real.log_le_log (place_pos _ hw) hu)
    (div_pos ht hn').le).trans ?_
  rw [Real.log_mul (by norm_num) hp.ne', mul_add,add_comm]
  exact add_le_add_left hl _

theorem overhead_pos (t : ℝ) (D n : ℕ) (ht : 0 < t) :
    0 ≤ overheadAux t D n :=
  mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast Nat.succ_pos (n*D)))

theorem reserve (B : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, B < n * (δ / 2) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (B / (δ / 2))
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (div_lt_iff₀ (half_pos hδ)).mp (hN.trans_le (Nat.cast_le.mpr hn))


end
end Erdos366.Prices.Other
