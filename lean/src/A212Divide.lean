import A212Numerator
import A212Finite

namespace Erdos366.Prices.Approx
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge
open Filter NumberField Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K : Type*} [Field K] [NumberField K]

/-- Divide by the same denominator at every place.
The finite-place precision here only requires a unit at the requested places. -/
theorem approximate (A : Finset (Place K)) {m C n : ℕ} {R : ℝ}
    (hm : 0 < m) (hC : 0 < C)
    (hL : fieldLoss K - 50 ≤ log m - n * (R + log C))
    (hloc : ∀ w : FinPlace K, Place.fin w ∈ A →
      ¬ w.resPrime.val ∣ m ∧ w.abv (C : K) ≤ exp (-R))
    (a : Place K → K) (ha : ∀ w : FinPlace K, w.abv (a (.fin w)) ≤ 1) (y : K) :
    ∃ z : 𝓞 K, (z : K) ≠ y ∧
      ∀ w ∈ A, w.abv ((z : K) / (m : K) - a w) ≤ exp (-R * n) := by
  obtain ⟨z,hz,hf,hi⟩ := numerator hm hC hL a ha y
  have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  refine ⟨z,hz,fun w hw => ?_⟩
  rw [div_sub' hmK, map_div₀]
  cases w with
  | inf w =>
    have hv : (Place.inf w).abv (m : K) = m := InfinitePlace.map_natCast _ _
    rw [hv, div_le_iff₀ (Nat.cast_pos.mpr hm), mul_comm (exp _)]
    exact hi w
  | fin w =>
    obtain ⟨hu,hl⟩ := hloc w hw
    rw [Place.abv_fin, unit_of_avoids w hu, div_one, mul_comm (-R), exp_nat_mul]
    exact (hf w).trans (pow_le_pow_left₀ (w.abv.nonneg _) hl n)

end
end Erdos366.Prices.Approx
