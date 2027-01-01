import AA19Linear

namespace Erdos366.Cells
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set MeasureTheory
open OAI.NumberTheory.Beal.Profile Erdos366.Sep
open scoped Classical
variable {p : Nat.Primes} {β γ : Type}
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost
open Erdos366.Columns Erdos366.Diagonal Erdos366.Bands Erdos366.Flag

/-- Integral of the aligned orders. No partition occurs in this definition. -/
def weight [Fintype β] (A : Family p β) (q : β → ℕ) : ℝ :=
  ∫ u in base p, if h : u ∈ base p then
    let := (pattern_finite A h).fintype
    (∑ z : pattern A u, (q z.val.2:ℝ)) / u^2 else 0

theorem weight_cells [Fintype β] [Fintype γ] (A : Family p β) (c : ℝ → γ)
    (hc : ∀ y, MeasurableSet {u | c u = y}) (q : β → ℕ) :
    weight A q = ∑ i : Cell A true γ, (∑ z : i.val, (q z.val.2:ℝ)) * width (piece c i) :=
  (weight_integral A true c hc q).2

theorem weight_nonneg [Fintype β] (A : Family p β) (q : β → ℕ) :
    0 ≤ weight A q := by
  refine integral_nonneg fun u => ?_
  split
  · dsimp only
    positivity
  · exact le_rfl

theorem scalar_width {s : Set ℝ} (hs : IsBand s) (K : ℝ) :
    (∫ u in s, K / u^2) = K * width s := by
  simp only [width_eq hs, ← integral_const_mul,mul_one_div]

/-- Transfer a uniform energy estimate using the reciprocal width. -/
theorem error_band {s : Set ℝ} (hs : IsBand s) {K d : ℝ} (G : ℝ → ℝ)
    (hi : IntegrableOn (fun u => G u / u^2) s)
    (hb : ∀ u ∈ s, |K - G u| ≤ d) :
    |K * width s - (∫ u in s, G u / u^2)| ≤ d * width s := by
  have hlo : (K-d) * width s ≤ ∫ u in s, G u / u^2 := by
    rw [← scalar_width hs]
    apply setIntegral_mono_on (band_integrable hs (fun _ => K-d) continuous_const) hi hs.measurable
    intro u hu
    exact div_le_div_of_nonneg_right (by linarith [(abs_sub_le_iff.mp (hb u hu)).1]) (sq_nonneg u)
  have hhi : (∫ u in s, G u / u^2) ≤ (K+d) * width s := by
    rw [← scalar_width hs]
    apply setIntegral_mono_on hi (band_integrable hs (fun _ => K+d) continuous_const) hs.measurable
    intro u hu
    exact div_le_div_of_nonneg_right (by linarith [(abs_sub_le_iff.mp (hb u hu)).2]) (sq_nonneg u)
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

theorem error_linear {s : Set ℝ} (hs : IsBand s) {X H Q ε : ℝ}
    (hQ : 0 ≤ Q) (h : ∀ u ∈ s, |X-u*H| ≤ ε) :
    |X * Q * width s - H * (Q * ∫ u in s, (1:ℝ) / u)| ≤ ε * Q * width s := by
  have he : H * (Q * ∫ u in s, (1:ℝ) / u) = ∫ u in s, (u*H)*Q / u^2 := by
    rw [← integral_const_mul, ← integral_const_mul]
    apply setIntegral_congr_fun hs.measurable
    intro u hu
    have hu' := (hs.pos hu).ne'
    dsimp
    field_simp
  rw [he]
  apply error_band hs (fun u => (u*H)*Q) (band_integrable hs _ (by fun_prop))
  intro u hu
  rw [← sub_mul,abs_mul,abs_of_nonneg hQ]
  exact mul_le_mul_of_nonneg_right (h u hu) hQ

end
end Erdos366.Cells
