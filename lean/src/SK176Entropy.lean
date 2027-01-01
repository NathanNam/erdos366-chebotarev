import SK175Law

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

/-- The tangent bound at 1/2 gives a binary entropy estimate without
rounding any logarithms. -/
theorem entropyTerm176 {x : ℝ} (hx : 0 < x) :
    -(x * Real.log x) ≤ x * Real.log 2 + 1/2 - x := by
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (show 0 < ((2 : ℝ) * x)⁻¹ by positivity)) hx.le
  rw [Real.log_inv, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx.ne', mul_sub,
    show x * (2 * x)⁻¹ = 1/2 by field_simp] at h
  linarith only [h]

/-- The library's independent auxiliary fee fits mode R when the RMS
term is at most log 2. Here z is band.lo / band.hi. -/
theorem modeRBound176 {z : ℝ} (h0 : 0 < z) (h1 : z < 1) :
    (1-z) * (WindowPrice.psi z + Real.log 2) ≤ Real.log 5 := by
  have hz : 0 < 1-z := sub_pos.mpr h1
  have ent : -(z * Real.log z) - (1-z) * Real.log (1-z) ≤ Real.log 2 := by
    linarith only [entropyTerm176 h0, entropyTerm176 hz]
  have hγ : (1-z) * (1-Real.eulerMascheroniConstant) ≤ Real.log 2 := by
    calc
      _ ≤ (1-z) * (1/2) := mul_le_mul_of_nonneg_left
        (by linarith only [Real.one_half_lt_eulerMascheroniConstant]) hz.le
      _ ≤ Real.log 2 := by linarith only [h0, Real.log_two_gt_d9]
  have hp : (1-z) * WindowPrice.psi z ≤ Real.log 2 := by
    unfold WindowPrice.psi
    rw [mul_div_assoc', mul_sub, mul_div_cancel₀ _ hz.ne']
    linarith only [hγ, ent]
  calc
    _ ≤ Real.log 2 + Real.log 2 := by
      rw [mul_add]
      exact add_le_add hp (mul_le_of_le_one_left (Real.log_nonneg (by norm_num))
        (sub_le_self _ h0.le))
    _ ≤ Real.log 5 := by
      rw [← Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
      exact Real.log_le_log (by norm_num) (by norm_num)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.entropyTerm176
#print axioms Erdos366.Skeleton.Neutral.modeRBound176
