import PulsePNTConsequence
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
open Filter MeasureTheory Chebyshev Finset
open scoped Topology Interval ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Global366.PulsePNT

/-- The zero term is zero, including at the lower endpoint. -/
def harmonic (x : ℝ) : ℝ := ∑ n ∈ Icc 0 ⌊x⌋₊, Λ n / (n:ℝ)

def ScalarInput : Prop :=
  Tendsto (fun x => harmonic x - Real.log x) atTop (𝓝 (-Real.eulerMascheroniConstant))

theorem harmonic_by_psi {x : ℝ} (hx : 1 ≤ x) :
    harmonic x - Real.log x = ψ x / x + J x := by
  have hf : ∀ t ∈ Set.Icc 1 x, DifferentiableAt ℝ (fun t : ℝ => t⁻¹) t := by
    intro t ht
    exact differentiableAt_inv (zero_lt_one.trans_le ht.1).ne'
  have hg : ContinuousOn (deriv (fun t : ℝ => t⁻¹)) (Set.Icc 1 x) := by
    rw [deriv_inv']
    exact ((continuousOn_id.pow 2).inv₀ fun _ ht =>
      (pow_pos (zero_lt_one.trans_le ht.1) _).ne').neg
  have h := sum_mul_eq_sub_integral_mul₀ (fun n => Λ n) (by simp) x hf
    hg.integrableOn_Icc
  have hk (t : ℝ) : -(t^2)⁻¹ * ψ t = -discrepancy t - t⁻¹ := by
    by_cases ht : t = 0
    · simp [ht,discrepancy]
    unfold discrepancy
    field_simp
    ring
  simp only [deriv_inv', ← psi_eq_sum_Icc, hk, ← intervalIntegral.integral_of_le hx,
    inv_mul_eq_div] at h
  have hx0 := zero_lt_one.trans_le hx
  have hi : IntervalIntegrable (fun t : ℝ => t⁻¹) volume 1 x :=
    (continuousOn_id.inv₀ (by rw [Set.uIcc_of_le hx]; exact fun _ ht =>
      (zero_lt_one.trans_le ht.1).ne')).intervalIntegrable
  have hh : IntervalIntegrable (fun t => -discrepancy t) volume 1 x := (integrable zero_lt_one hx0).neg
  rw [intervalIntegral.integral_sub hh hi,
    intervalIntegral.integral_neg, integral_inv_of_pos zero_lt_one hx0,div_one] at h
  unfold harmonic J
  linarith

theorem psi_by_harmonic {x : ℝ} (hx : 1 ≤ x) :
    ψ x = x * harmonic x - ∫ t in (1:ℝ)..x, harmonic t := by
  let c (n : ℕ) := Λ n / (n:ℝ)
  have h := sum_mul_eq_sub_integral_mul₀ (f := fun t : ℝ => t) c (by simp [c]) x
    (fun _ _ => differentiableAt_id) (by simp)
  have hm (n : ℕ) : (n:ℝ) * c n = Λ n := by
    by_cases hn : n = 0
    · simp [hn]
    exact mul_div_cancel₀ _ (by exact_mod_cast hn)
  simp only [hm,deriv_id'',one_mul] at h
  rw [psi_eq_sum_Icc,intervalIntegral.integral_of_le hx]
  exact h

end Global366.PulsePNT
end
open Global366.PulsePNT
#print axioms harmonic_by_psi
#print axioms psi_by_harmonic
