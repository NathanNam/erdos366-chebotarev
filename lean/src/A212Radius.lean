import OAI.NumberTheory.Transcendence.Arith.Gauge.Minkowski
import OAI.NumberTheory.Transcendence.Arith.Place.Value

namespace Erdos366.Prices.Approx
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge
open Filter NumberField Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K : Type*} [Field K] [NumberField K]

/-- Logarithmic radius with a common exact finite-place modulus. -/
def radius (C n : ℕ) (L : ℝ) (w : Place K) : ℝ :=
  log (w.abv ((C : K)^n)) + arch w L

theorem radius_mean (C n : ℕ) (L : ℝ) : HasMean (radius (K := K) C n L) L := by
  have h := (hasMean_log (P := Place K) ((C : K)^n)).add (hasMean_arch L)
  rw [zero_add] at h
  exact h

theorem radius_fin {C : ℕ} (hC : 0 < C) (n : ℕ) (L : ℝ) (w : FinPlace K) :
    exp (radius C n L (.fin w)) = w.abv ((C : K)^n) := by
  have h : (C : K) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
  rw [radius, arch_eq_zero (by simp), add_zero, Place.abv_fin, exp_log]
  exact w.abv.pos (pow_ne_zero _ h)

theorem radius_inf {C m : ℕ} (hm : 0 < m)
    (R : ℝ) (n : ℕ) (w : InfinitePlace K) :
    exp (radius C n (log m - n * (R + log C)) (.inf w)) = m * exp (-R * n) := by
  have hv : (Place.inf w).abv (C : K) = C := InfinitePlace.map_natCast _ _
  rw [radius, arch_eq (by simp), map_pow, hv, log_pow]
  rw [show (n:ℝ) * log C + (log m - n * (R + log C)) = log m + -R * n by ring,
    exp_add, exp_log (by positivity : (0:ℝ) < m)]

end
end Erdos366.Prices.Approx
