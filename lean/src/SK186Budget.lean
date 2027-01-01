import SK186Estimate

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith
open Erdos366.Skeleton.Depths Erdos366.BatchGate Erdos366.RingGate
open Global366 Global366.SlotEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8400

variable {E : Type} [Field E] [NumberField E] {N : ℕ}
  {A B : Type} [Fintype A] [Fintype B]

open Real Filter

def drift186 (m : ℕ) (δ : ℝ) : ℝ := log (1+δ) - log (1 - m * δ)

theorem driftLimit186 (m : ℕ) : Tendsto (fun G : ℕ => drift186 m ((G:ℝ)+1)⁻¹) atTop (𝓝 0) := by
  have ht : Tendsto (fun G : ℕ => ((G:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have h₁ := (tendsto_const_nhds (x := (1:ℝ))).add ht
  have h₂ := (tendsto_const_nhds (x := (1:ℝ))).sub (ht.const_mul (m:ℝ))
  simpa only [drift186,mul_zero,add_zero,sub_zero,Real.log_one] using
    ((h₁.log (by norm_num)).sub (h₂.log (by simp)))

theorem logEnvelope186 {δ : ℝ} (hd : 0 ≤ δ) (hn : (N:ℝ) * δ < 1)
    {d r : ℝ} (hr : 0 < r)
    (h : (1 - (N:ℝ)*δ)*r ≤ d ∧ d ≤ (1+δ)*r) :
    |log d - log r| ≤ drift186 N δ := by
  have h₁ := sub_pos.mpr hn
  have h₂ : 0 < 1+δ := by positivity
  have hle := Real.log_le_log (mul_pos h₁ hr) h.1
  have hge := Real.log_le_log ((mul_pos h₁ hr).trans_le h.1) h.2
  rw [Real.log_mul h₁.ne' hr.ne'] at hle
  rw [Real.log_mul h₂.ne' hr.ne'] at hge
  have h₃ : log (1 - N * δ) ≤ 0 :=
    Real.log_nonpos h₁.le (sub_le_self _ (mul_nonneg (by positivity) hd))
  have h₄ := Real.log_nonneg (show 1 ≤ 1+δ by linarith)
  unfold drift186
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem rel186 {H Q q δ r a : ℝ} (hh : 1 ≤ H) (hd : 0 ≤ δ)
    (hQ : H^5 ≤ Q * δ) (hq : Q ≤ q) (hr : 0 ≤ r)
    (hl : 1 ≤ H * r) (ha : a ≤ H^4) : a ≤ δ * (q * r) := by
  calc
    a ≤ H^4 := ha
    _ ≤ H^4 * (H*r) := le_mul_of_one_le_right (by positivity) hl
    _ = H^5*r := by ring
    _ ≤ q*δ*r := mul_le_mul_of_nonneg_right
      (hQ.trans (mul_le_mul_of_nonneg_right hq hd)) hr
    _ = _ := by ring

theorem roundBound186 {H Q r : ℝ} (hh : 2 ≤ H) (hQ : H ≤ Q)
    {x y : ℂ} (h : ‖x - (r : ℂ)*y‖ ≤ H) (hr : 0 ≤ r) (hq : r ≤ 2 * Q)
    (hy : ‖y‖ ≤ H * H) : ‖x‖ ≤ Q^5 := by
  have h₀ : 2 ≤ Q := hh.trans hQ
  have h₁ : 1 ≤ Q := by linarith
  have h₂ : Q ≤ Q^4 := by
    simpa only [pow_one] using pow_le_pow_right₀ h₁ (show 1 ≤ (4:ℕ) by decide)
  calc
    _ ≤ ‖x - (r:ℂ)*y‖ + ‖(r:ℂ)*y‖ := norm_le_norm_sub_add _ _
    _ ≤ Q + (Q * Q) * (Q * Q) := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
      exact add_le_add (h.trans hQ) (mul_le_mul
        (hq.trans (mul_le_mul_of_nonneg_right h₀ (by linarith))) (hy.trans
          (mul_self_le_mul_self (by linarith) hQ)) (norm_nonneg _) (by positivity))
    _ ≤ 2 * Q^4 := by linarith only [h₂]
    _ ≤ _ := by rw [pow_succ' Q 4]; exact mul_le_mul_of_nonneg_right h₀ (by positivity)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.drift186
#print axioms Erdos366.Skeleton.Neutral.driftLimit186
#print axioms Erdos366.Skeleton.Neutral.logEnvelope186
#print axioms Erdos366.Skeleton.Neutral.rel186
#print axioms Erdos366.Skeleton.Neutral.roundBound186
