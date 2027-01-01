import SK265Range

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


theorem large265 {H : ℝ} (hH : 0 < H) (T : ℝ) :
    ∀ᶠ g : ℕ in atTop, 2 ≤ g ∧ H*(g:ℝ) + radius203 g H ≤ (g:ℝ)^6/2 ∧ 2*T ≤ (g:ℝ)^6/4 := by
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (302*H)),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (8*T))] with g hg hh ht
  have h : (1:ℝ) ≤ g := by exact_mod_cast (show 1 ≤ g from one_le_two.trans hg)
  have hp : (g:ℝ) ≤ (g:ℝ)^2 := by nlinarith
  have hs : Real.sqrt g ≤ (g:ℝ) := Real.sqrt_le_iff.mpr ⟨by positivity,hp⟩
  have hl : Real.log g ≤ (g:ℝ) := (Real.log_le_sub_one_of_pos (by positivity)).trans
    (sub_le_self _ zero_le_one)
  have hu : radius203 g H ≤ 150 * H * (g:ℝ)^2 := by
    unfold radius203
    rw [mul_assoc, sq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hs hl (Real.log_nonneg h) (by positivity)) (by positivity)
  have hx := mul_le_mul_of_nonneg_right hh (sq_nonneg (g:ℝ))
  have h₃ := pow_le_pow_right₀ h (show 3 ≤ 6 by decide)
  have h₆ := pow_le_pow_right₀ h (show 2 ≤ 6 by decide)
  exact ⟨hg,by linarith only [hu,hx,h₃,mul_le_mul_of_nonneg_left hp hH.le],
    by linarith only [ht,hp,h₆]⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.large265
