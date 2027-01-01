import PulsePNTLocal
open Filter MeasureTheory Set Chebyshev
open scoped Topology Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Global366.PulsePNT


/-- Discrepancy for the fixed test on [1,2), including the B-R term. -/
def remainder (x : ℝ) : ℝ := (x/2 - ψ x + ψ (x/2))/x^2

/-- Contribution of the common pulse mean 1/2 to the test against the dyadic band. -/
def constantPart (x : ℝ) : ℝ := ∫ t in (1:ℝ)..x, remainder t/2

theorem remainder_eq (t : ℝ) : remainder t / 2 = -discrepancy t / 2 + discrepancy (t/2) / 8 := by
  by_cases ht : t = 0
  · simp [ht,remainder,discrepancy]
  unfold remainder discrepancy
  field_simp
  ring

theorem constantPart_eq (x : ℝ) (hx : 0 < x) :
    constantPart x = -J x / 2 + J (x/2) / 4 - J (1/2) / 4 := by
  have hd := integrable zero_lt_one hx
  have hh := integrable (a := 1/2) (b := x/2) (by norm_num) (by positivity)
  have hi : IntervalIntegrable (fun t => discrepancy (t/2)) volume 1 x := by
    have hi' := hh.comp_mul_right (c := (2:ℝ)⁻¹)
    simpa [div_eq_mul_inv,mul_assoc] using hi'
  have hn : IntervalIntegrable (fun t => -discrepancy t) volume 1 x := hd.neg
  unfold constantPart
  simp only [remainder_eq]
  rw [intervalIntegral.integral_add (hn.div_const _) (hi.div_const _),
    intervalIntegral.integral_div, intervalIntegral.integral_neg,
    intervalIntegral.integral_div,intervalIntegral.integral_comp_div discrepancy
      (by norm_num : (2:ℝ) ≠ 0), smul_eq_mul, ← J_sub (1/2) (x/2) (by norm_num) (by positivity)]
  unfold J
  ring

end Global366.PulsePNT
end
open Global366.PulsePNT
#print axioms remainder
#print axioms constantPart
#print axioms remainder_eq
#print axioms constantPart_eq
