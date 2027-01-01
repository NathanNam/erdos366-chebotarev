import SK142Tests

/-! Numerical prerequisites of the test comparison, Spectral 12541–12544.
Separation of enlarged bands is a different requirement. -/
namespace Erdos366.Skeleton.Neutral
open Filter
open Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n)

theorem growth (U : ℝ) (q : ∀ G : ℕ, Plan d G) (hg : geometry d q) :
    ∀ᶠ G : ℕ in atTop, (G:ℝ)^250 < (G:ℝ)^300 / jetLoss d ∧
      (∀ α, (q G).floor α + U < (G:ℝ)^250) := by
  obtain ⟨C, k, _, h⟩ := hg.1
  have large (t : ℝ) : ∀ᶠ G : ℕ in atTop, t < (G:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop t)
  filter_upwards [h, large 3, large U, large C, large (jetLoss d)]
    with G hG h3 hU hC hj
  have h1 : 1 ≤ (G:ℝ) := le_trans (by norm_num : (1:ℝ) ≤ 3) h3.le
  have h0 : 0 < (G:ℝ) := lt_of_lt_of_le zero_lt_one h1
  constructor
  · apply (lt_div_iff₀ (by unfold jetLoss; positivity : 0 < jetLoss d)).mpr
    calc
      (G:ℝ)^250 * jetLoss d < (G:ℝ)^250 * G := mul_lt_mul_of_pos_left hj (pow_pos h0 _)
      _ = (G:ℝ)^251 := (pow_succ _ 250).symm
      _ ≤ (G:ℝ)^300 := pow_le_pow_right₀ h1 (by decide : 251 ≤ 300)
  · intro α
    have hf := (abs_le.mp (hG.2.2.2.2 α)).2
    have h2 : C * G ≤ (G:ℝ)^2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hC.le h0.le
    have h26 : (G:ℝ)^2 ≤ (G:ℝ)^6 := pow_le_pow_right₀ h1 (by decide : 2 ≤ 6)
    have h16 : (G:ℝ) ≤ (G:ℝ)^6 := by
      simpa only [pow_one] using pow_le_pow_right₀ h1 (by decide : 1 ≤ 6)
    calc
      (q G).floor α + U ≤ (G:ℝ)^6 * 3 := by linarith only [hf,h2,h26,h16,hU]
      _ < (G:ℝ)^6 * G := mul_lt_mul_of_pos_left h3 (pow_pos h0 _)
      _ = (G:ℝ)^7 := (pow_succ _ 6).symm
      _ ≤ (G:ℝ)^250 := pow_le_pow_right₀ h1 (by decide : 7 ≤ 250)

end
end Erdos366.Skeleton.Neutral
