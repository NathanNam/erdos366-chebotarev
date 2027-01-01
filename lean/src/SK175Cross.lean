import SK142Calls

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

open WindowPrice
open Real

/-- The two reciprocal intervals are both [1,2]. A conjugate pair
reflects the second interval to [−2,−1] in the off-diagonal term. -/
theorem pairCross175 :
    rawBetween (1,2) (-2,-1) = 10 * Real.log 2 - 6 * Real.log 3 := by
  unfold rawBetween
  norm_num
  rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
  push_cast
  ring

theorem pairCrossLower175 : 1 / 4 < rawBetween (1,2) (-2,-1) := by
  rw [pairCross175]
  have he : 10 * Real.log 2 - 6 * Real.log 3 = Real.log ((2:ℝ)^10/3^6) := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    norm_num
  rw [he]
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < ((2:ℝ)^10/3^6)⁻¹ by norm_num)
  rw [Real.log_inv] at h
  linarith only [h]

theorem chargeOne175 : rawOne (1,2) = 2 * WindowPrice.psi (1/2) := by
  unfold rawOne WindowPrice.psi
  norm_num
  rw [one_div, Real.log_inv]
  ring

theorem constant175 : 0 < jointConstant ∧ jointConstant < 12 := by
  unfold jointConstant
  refine ⟨by positivity, ?_⟩
  have ha : Real.sqrt 17 < 5 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  have hb : Real.sqrt ((11 + 3 * Real.sqrt 17) / 2) < 4 := by
    rw [Real.sqrt_lt (by positivity) (by norm_num)]
    linarith
  have hc : Real.exp ((Real.sqrt 17 - 3)/4) < 3 :=
    (Real.exp_lt_exp.mpr (show (Real.sqrt 17 - 3) / 4 < 1 by linarith)).trans
      (lt_trans Real.exp_one_lt_d9 (by norm_num))
  exact (mul_lt_mul_of_pos_right hb (Real.exp_pos _)).trans
    ((mul_lt_mul_of_pos_left hc (by norm_num : (0:ℝ) < 4)).trans_eq (by norm_num))

/-- Even after the finite correction the grouped formula is strictly
cheaper at equal RMS sizes. Here y = sqrt (1 + Y²). -/
theorem pairGap175 (y : ℝ) (hy : 100 ≤ y) :
    rawOne (1,2) - rawBetween (1,2) (-2,-1)/2 +
      Real.log (y^2 + jointConstant * y) + 1/200 <
        2 * (WindowPrice.psi (1/2) + Real.log (y^2) / 2) := by
  have h : 0 < y := by linarith
  have hC := constant175
  have h₁ : 0 < y^2 + jointConstant * y := by have := hC.1; positivity
  have le := Real.log_le_sub_one_of_pos (div_pos h₁ (pow_pos h 2))
  rw [Real.log_div h₁.ne' (pow_pos h 2).ne'] at le
  have ub : (y^2 + jointConstant * y) / y^2 - 1 < 12/100 := by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ (pow_pos h 2)]
    nlinarith only [mul_lt_mul_of_pos_right hC.2 h, mul_le_mul_of_nonneg_right hy h.le]
  linarith only [le, ub, pairCrossLower175, chargeOne175]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pairCross175
#print axioms Erdos366.Skeleton.Neutral.pairCrossLower175
#print axioms Erdos366.Skeleton.Neutral.chargeOne175
#print axioms Erdos366.Skeleton.Neutral.constant175
#print axioms Erdos366.Skeleton.Neutral.pairGap175
