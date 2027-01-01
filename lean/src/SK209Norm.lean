import SK197Stage

namespace Erdos366.Skeleton.Neutral
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Prices.Laws
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
local notation "Qbar" => AlgebraicClosure ℚ

open NumberField Erdos366.Prices.Cut Erdos366.Prices.LocalCost Erdos366.Prices.Other
open scoped BigOperators

variable {J X ν F : Type} [Fintype J] [Fintype X] [Field F]

/-- Exact square norm, with independent copies of the assignment but a
common torus point at which all the deformations are evaluated. -/
theorem squareNorm209 (e : F →+* ℂ) (z : ν → ℂ) (P : J → X → MvPolynomial ν F) :
    Real.sqrt (∑ x, ‖MvPolynomial.eval₂ e z (tpi P x)‖^2) =
      ∏ j, Real.sqrt (∑ x, ‖MvPolynomial.eval₂ e z (P j x)‖^2) := by
  rw [← Real.sqrt_prod _ (fun j _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  congr 1
  rw [Fintype.prod_sum]
  change (∑ x, ‖MvPolynomial.eval₂Hom e z (tpi P x)‖^2) = _
  simp only [tpi, map_prod, norm_prod, Finset.prod_pow, MvPolynomial.coe_eval₂Hom]

/-- Combining the individual estimates costs their mean. This holds
even if the exponents have different signs. -/
theorem normMean209 [Nonempty J] (q : J → ℝ) (hq : ∀ j, 0 ≤ q j)
    (g : J → ℝ) {H C A n δ : ℝ} (hn : 0 ≤ n) (hδ : 0 < δ)
    (hg : (𝔼 j, g j) ≤ H)
    (h : ∀ j, q j ≤ Real.exp (n * (A + (1+δ) * g j + δ*C))) :
    ∏ j, q j ≤ Real.exp (Fintype.card J * (n * (A + (1+δ) * H + δ*C))) := by
  apply (Finset.prod_le_prod₀ (fun j _ => hq j) (fun j _ => h j)).trans
  rw [← Real.exp_sum, Real.exp_le_exp]
  have hcard : 0 < (Fintype.card J : ℝ) := by positivity
  have hsum : (∑ j, g j) ≤ Fintype.card J * H := by
    rw [← Fintype.card_mul_expect]
    exact mul_le_mul_of_nonneg_left hg hcard.le
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
  calc
    _ ≤ n * ((Fintype.card J * A + (1+δ)*(Fintype.card J * H)) +
        Fintype.card J * (δ*C)) := by gcongr
    _ = _ := by ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.squareNorm209
#print axioms Erdos366.Skeleton.Neutral.normMean209
