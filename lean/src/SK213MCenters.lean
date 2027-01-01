import SK213Mix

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


open Finset
open scoped BigOperators RealInnerProductSpace
variable {X : Type} [Fintype X] [Nonempty X]

/-- Subtracting the mean does not increase the second moment. -/
theorem centerMoment213 (u : X → ℂ) :
    (𝔼 x, ‖u x - (𝔼 y, u y)‖^2) ≤ 𝔼 x, ‖u x‖^2 := by
  let m := 𝔼 y, u y
  have hm : (𝔼 x, (u x - m)) = 0 := by rw [expect_sub_distrib,Fintype.expect_const,sub_self]
  have hs : (∑ x, (u x - m)) = 0 := by rw [← Fintype.card_smul_expect, hm, smul_zero]
  have hz : (𝔼 x, ⟪u x - m, m⟫) = 0 := by
    rw [expect_eq_sum_div_card, ← sum_inner, hs, inner_zero_left,zero_div]
  calc
    _ ≤ (𝔼 x, ‖u x - m‖^2) + ‖m‖^2 := le_add_of_nonneg_right (sq_nonneg _)
    _ = 𝔼 x, ‖u x - m + m‖^2 := by
      simp_rw [norm_add_sq_real]
      rw [expect_add_distrib,expect_add_distrib,← mul_expect,hz,mul_zero,add_zero,Fintype.expect_const]
    _ = _ := by simp only [sub_add_cancel]

section
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

/-- The residual estimate uses the square of the scaled row length,
without any factor for the number of words. -/
theorem weighted213 (v : I → ℂ) (Y : ∀ i, A i → ℂ) (S : I → ℝ) {D h : ℝ}
    (hv : (∑ i, ‖v i‖^2 * (S i)^2) ≤ Real.exp D ^ 2)
    (hY : ∀ i, (𝔼 x, ‖Y i x‖^2) ≤ (S i * Real.exp h)^2) :
    (𝔼 x : ∀ i, A i, ‖∑ i, v i * (Y i (x i) - (𝔼 y, Y i y))‖^2) ≤ Real.exp (D+h)^2 := by
  let Z := fun i (x : A i) => Y i x - (𝔼 y, Y i y)
  have hz (i : I) : (𝔼 x, Z i x) = 0 := by
    simp only [Z, expect_sub_distrib,Fintype.expect_const,sub_self]
  rw [mix213 v Z hz, Real.exp_add,mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hv (sq_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left ((centerMoment213 _).trans (hY i)) (sq_nonneg _)

end

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.centerMoment213
#print axioms Erdos366.Skeleton.Neutral.weighted213
