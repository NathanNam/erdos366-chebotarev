import SK186Estimate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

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

theorem reserveSmall186 {p : ℕ → ℕ}
    (hp : Tendsto (fun G : ℕ => log (p G) / (log G)^3) atTop (𝓝 1)) (C : ℝ) :
    ∀ᶠ G : ℕ in atTop, |C * log (p G)| ≤ (G:ℝ)^2 := by
  have hl : Tendsto (fun G : ℕ => (log G)^3 / (G:ℝ)^2) atTop (𝓝 0) := by
    have hs := (isLittleO_log_rpow_rpow_atTop ((3:ℕ):ℝ) (show 0 < ((2:ℕ):ℝ) by norm_num))
    simpa only [Function.comp_def,Real.rpow_natCast] using
      hs.tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim := (hp.mul hl).const_mul C
  rw [mul_zero,mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    hlim.eventually (lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop 1)] with G h₁ h₂ h₃
  have hg : 0 < (G:ℝ) := zero_lt_one.trans h₃
  have hn : (log G)^3 ≠ 0 := (pow_pos (log_pos h₃) 3).ne'
  have he : C * (log (p G) / (log G)^3 * ((log G)^3 / (G:ℝ)^2)) =
      C * log (p G) / (G:ℝ)^2 := by
    rw [div_mul_div_cancel₀ hn, mul_div_assoc]
  rw [he] at h₁ h₂
  exact abs_le.mpr ⟨by linarith only [(lt_div_iff₀ (sq_pos_of_pos hg)).mp h₂],
    by linarith only [(div_lt_iff₀ (sq_pos_of_pos hg)).mp h₁]⟩

theorem balance186 {t r : ℝ} (h : |r| ≤ t) :
    |exp r| ≤ exp t ∧ 1 ≤ |exp r| * exp t := by
  rw [abs_of_pos (exp_pos _),← exp_add]
  exact ⟨exp_le_exp.mpr ((le_abs_self _).trans h),
    one_le_exp_iff.mpr (by linarith [(abs_le.mp h).1])⟩

theorem scales186 (B : Type) (b : A → ℝ) (D : ℕ → ℝ)
    (hD : ∀ᶠ G : ℕ in atTop, |D G| ≤ (G:ℝ)^2) :
    ∀ᶠ G : ℕ in atTop, ∀ j : Letters A B,
      |factors b (D G) j| ≤ exp ((G:ℝ)^2) ∧
      1 ≤ |factors b (D G) j| * exp ((G:ℝ)^2) := by
  have ha : ∀ᶠ G : ℕ in atTop, ∀ j, |b j| ≤ (G:ℝ)^2 := by
    apply eventually_all.mpr
    intro j
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (max 1 |b j|))] with G h
    have he := max_le_iff.mp h
    exact he.2.trans (by simpa only [pow_one] using pow_le_pow_right₀ he.1 (show 1 ≤ (2:ℕ) by decide))
  filter_upwards [ha,hD] with G hg hd
  rintro (a|b'|c)
  · exact balance186 (hg a)
  · simpa only [factors,Sum.elim_inr,Sum.elim_inl,Real.exp_zero] using
      (balance186 (t := (G:ℝ)^2) (r := 0) (by rw [abs_zero]; positivity))
  · exact balance186 (by rw [abs_neg]; exact hd : |-(D G)| ≤ (G:ℝ)^2)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.reserveSmall186
#print axioms Erdos366.Skeleton.Neutral.balance186
#print axioms Erdos366.Skeleton.Neutral.scales186
