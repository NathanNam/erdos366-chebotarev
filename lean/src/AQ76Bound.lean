import AQ76Growth

namespace Erdos366.CascadeGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open scoped Classical
open Filter

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem grow {F : Law ι} {c Y Z : ℝ} {x y : Vec ι}
    (hF : ∀ j, rowMass F j ≤ Real.exp c) (hx : Bound Y x) (hy : Bound Z y) :
    Bound (Y+Z+c) (F x y) := by
  intro j
  rw [expanded,Real.exp_add,Real.exp_add]
  apply le_trans (natabs_sum _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hF j) (by positivity : 0 ≤ Real.exp Y * Real.exp Z))
  unfold rowMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l _
  apply le_trans (natabs_sum _)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [Int.natAbs_mul, Int.natAbs_mul,Nat.cast_mul,Nat.cast_mul, mul_assoc]
  exact mul_le_mul (hx l) (mul_le_mul_of_nonneg_right (hy k) (by positivity))
    (by positivity) (Real.exp_nonneg _)

theorem mass_exists (F : Law ι) :
    ∃ c : ℝ, c = Real.log (1 + ∑ j, rowMass F j) ∧ 0 ≤ c ∧
      ∀ j, rowMass F j ≤ Real.exp c := by
  have u : ∀ j, 0 ≤ rowMass F j := by intro j; unfold rowMass; positivity
  let t := ∑ j, rowMass F j
  have ht : 0 ≤ t := Finset.sum_nonneg (fun j _ => u j)
  refine ⟨Real.log (1+t),rfl,Real.log_nonneg (by linarith),fun j => ?_⟩
  have h : rowMass F j ≤ t := Finset.single_le_sum (fun k _ => u k) (Finset.mem_univ j)
  rw [Real.exp_log (by linarith : 0 < 1+t)]
  linarith

end
end Erdos366.CascadeGate
