import BF79Layout
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

namespace Erdos366.FreshGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor

open Real
def half (d w : ℝ) : ℝ := (arctan (d+w) - arctan (d-w))/2

theorem bisect {d w : ℝ} (p : 0 < w) (t : w ≤ d) :
    0 < tan (half d w) ∧ tan (half d w) ≤ w ∧ (strip d w p).mass ≤ axis (tan (half d w)) := by
  let A := arctan (d-w)
  let B := arctan (d+w)
  let r := half d w
  let c := (A+B)/2
  have lo : 0 ≤ A := arctan_nonneg.mpr (by linarith)
  have lt : A < B := arctan_strictMono (by linarith)
  have hi : B < π/2 := arctan_lt_pi_div_two _
  have er : r = (B-A)/2 := rfl
  have rp : 0 < r := by linarith
  have rh : r < π/2 := by linarith
  have tp := tan_pos_of_pos_of_lt_pi_div_two rp rh
  have cp : 0 < cos r := cos_pos_of_mem_Ioo ⟨by linarith,rh⟩
  have plus : B = c+r := by unfold c; linarith
  have minus : A = c-r := by unfold c; linarith
  have si : sin B - sin A = 2*cos c*sin r := by rw [plus,minus,sin_add,sin_sub];ring
  have co : cos B + cos A = 2*cos c*cos r := by rw [plus,minus,cos_add,cos_sub];ring
  have ca : 0 < cos A := cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩
  have cb : 0 < cos B := cos_pos_of_mem_Ioo ⟨by linarith,hi⟩
  have sA : sin A = (d-w)*cos A := by
    rw [← div_eq_iff ca.ne', ← tan_eq_sin_div_cos]; exact tan_arctan _
  have sB : sin B = (d+w)*cos B := by
    rw [← div_eq_iff cb.ne', ← tan_eq_sin_div_cos]; exact tan_arctan _
  have eq : tan r * (cos B + cos A) = sin B - sin A := by
    rw [co,si,tan_eq_sin_div_cos];field_simp
  refine ⟨tp,?_,?_⟩
  · apply le_of_mul_le_mul_right _ (add_pos cb ca)
    have dec : cos B ≤ cos A := cos_le_cos_of_nonneg_of_le_pi lo (by linarith) lt.le
    change tan r * _ ≤ _
    rw [eq,sA,sB]
    nlinarith
  · rw [Sector.mass_eq]
    change (axis (d+w)-axis (d-w))/2 ≤ axis (tan r)
    unfold axis
    rw [← sin_arctan,← sin_arctan,← sin_arctan,arctan_tan (by linarith : -(π/2) < r) rh]
    change (sin B-sin A)/2 ≤ sin r
    have sr : 0 ≤ sin r := sin_nonneg_of_nonneg_of_le_pi rp.le (by linarith)
    rw [si]
    nlinarith [mul_le_mul_of_nonneg_right (cos_le_one c) sr]

end
end Erdos366.FreshGate
