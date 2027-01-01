import BandOscTail
open Filter MeasureTheory Set Chebyshev
open scoped Topology Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Global366.PulsePNT

theorem linear_psi : LinearWeight ψ (Real.log 4 + 4) :=
  ⟨by positivity, psi_mono, fun t ht =>
    ⟨psi_nonneg _, psi_le_const_mul_self (zero_le_one.trans ht)⟩⟩

theorem linear_psi_half : LinearWeight (fun t => ψ (t/2)) (Real.log 4 + 4) := by
  refine ⟨linear_psi.1,fun _ _ h => psi_mono (by gcongr),fun t ht => ⟨psi_nonneg _,?_⟩⟩
  exact (psi_mono (half_le_self (zero_le_one.trans ht))).trans (linear_psi.2.2 t ht).2

theorem linear_half : LinearWeight (fun t => t/2) 1 := by
  refine ⟨zero_le_one,fun _ _ h => div_le_div_of_nonneg_right h (by norm_num),fun t ht => ?_⟩
  constructor <;> linarith

/-- Only monotonicity and Chebyshev's linear bound enter the convergence
of the centered integral. -/
theorem oscillation_limit {f : ℝ → ℝ}
    (hi : ∀ a b : ℝ, 1 ≤ a → a ≤ b → IntervalIntegrable (fun t => f t - 1/2) volume a b)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ, 1 ≤ a → a ≤ b → |∫ t in a..b, (f t - 1/2)| ≤ C) :
    ∃ L : ℝ, Tendsto (oscillation f) atTop (𝓝 L) := by
  obtain ⟨C,hC,hb⟩ := hb
  have h : BoundedPrimitive (fun t => f t - 1/2) C := ⟨hC,hi,hb⟩
  obtain ⟨L₁,h₁⟩ := h.weighted_limit linear_half
  obtain ⟨L₂,h₂⟩ := h.weighted_limit linear_psi
  obtain ⟨L₃,h₃⟩ := h.weighted_limit linear_psi_half
  refine ⟨L₁-L₂+L₃,((h₁.sub h₂).add h₃).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have i₁ := (h.short linear_half le_rfl hx).1
  have i₂ := (h.short linear_psi le_rfl hx).1
  have i₃ := (h.short linear_psi_half le_rfl hx).1
  rw [← intervalIntegral.integral_sub i₁ i₂,
    ← intervalIntegral.integral_add (i₁.sub i₂) i₃,
    intervalIntegral.integral_of_le hx, ← integral_Ico_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ico
  intro t _
  unfold remainder
  ring

end Global366.PulsePNT
end
open Global366.PulsePNT
#print axioms linear_psi
#print axioms linear_psi_half
#print axioms linear_half
#print axioms oscillation_limit
