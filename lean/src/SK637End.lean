import Q58Node
import H57SquareNorm
import SK294End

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


open Matrix Erdos366.Change Erdos366.Hermite
open scoped Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "H" => Matrix ι ι ℂ

set_option maxHeartbeats 4300000
set_option maxRecDepth 15000

omit [DecidableEq ι] in
theorem square637 (v : ι → ℂ) : ‖(EuclideanSpace.equiv ι ℂ).symm v‖ ^ 2 = (star v ⬝ᵥ v).re := by
  rw [EuclideanSpace.norm_sq_eq,hermitian_norm_sum]
  all_goals rfl

theorem contract637 {X : H} (hx : ‖X‖ < 1) (v : ι → ℂ) :
    ‖(EuclideanSpace.equiv ι ℂ).symm (X *ᵥ star v)‖ ≤ ‖(EuclideanSpace.equiv ι ℂ).symm v‖ := by
  have he : ‖(EuclideanSpace.equiv ι ℂ).symm (star v)‖ = ‖(EuclideanSpace.equiv ι ℂ).symm v‖ := by
    rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
    change Real.sqrt (∑ i, ‖star v i‖ ^ 2) = _
    simp only [Pi.star_apply,norm_star]
    rfl
  have hh := X.l2_opNorm_mulVec ((EuclideanSpace.equiv ι ℂ).symm (star v))
  rw [he] at hh
  exact hh.trans (mul_le_of_le_one_left (norm_nonneg _) hx.le)

theorem score637 {X : H} (hx : ‖X‖ < 1) (W : ι → ℂ) :
    ‖(EuclideanSpace.equiv ι ℂ).symm W‖ ^ 2 ≤ 2 * Q X W := by
  obtain ⟨v,hv⟩ := (solution hx W).exists
  have he := pow_le_pow_left₀ (norm_nonneg _) (contract637 hx v) 2
  rw [square637,square637] at he
  have hr : (star v ⬝ᵥ (X *ᵥ star v)).re = (star (X *ᵥ star v) ⬝ᵥ v).re := by
    rw [Matrix.star_dotProduct,Complex.star_def,Complex.conj_re]
  rw [square637,Q_eq hx hv,← hv]
  simp only [star_add,add_dotProduct,dotProduct_add,Complex.add_re]
  linarith only [he,hr]

theorem base637 {C : H} {r : ℝ} (hc : ‖C‖ ≤ r) (h : ι → ℂ) :
    (1-r)*‖(EuclideanSpace.equiv ι ℂ).symm h‖ ^ 2 ≤ (increment C 0 0 h).re := by
  rw [square637,increment_zero,Complex.sub_re,hermitian_norm_sum]
  have he := (Complex.re_le_norm _).trans (bilinear_estimate C h)
  have ht := mul_le_mul_of_nonneg_right hc (show 0 ≤ ∑ i, ‖h i‖ ^ 2 by positivity)
  linarith only [he,ht]

theorem shift637 {X C : H} {r : ℝ} (hc : ‖C‖ ≤ r) (hr : r < 1)
    (hx : ‖X‖ < 1) (W h : ι → ℂ) :
    (1-r)*‖(EuclideanSpace.equiv ι ℂ).symm (shift X W h)‖^2 ≤ 8 * (Q X W + (increment C 0 0 h).re) := by
  have hz : 0 ≤ r := (norm_nonneg C).trans hc
  have ht : ‖(EuclideanSpace.equiv ι ℂ).symm (shift X W h)‖ ≤ ‖(EuclideanSpace.equiv ι ℂ).symm W‖ + 2*‖(EuclideanSpace.equiv ι ℂ).symm h‖ := by
    rw [shift,map_add,map_add]
    refine (norm_add_le _ _).trans ?_
    have he := add_le_add (norm_add_le ((EuclideanSpace.equiv ι ℂ).symm W) ((EuclideanSpace.equiv ι ℂ).symm h)) (contract637 hx h)
    linarith only [he]
  have hs := pow_le_pow_left₀ (norm_nonneg _) ht 2
  have hs' : ‖(EuclideanSpace.equiv ι ℂ).symm (shift X W h)‖^2 ≤ 2*‖(EuclideanSpace.equiv ι ℂ).symm W‖^2+8*‖(EuclideanSpace.equiv ι ℂ).symm h‖^2 := by
    nlinarith only [hs,sq_nonneg (‖(EuclideanSpace.equiv ι ℂ).symm W‖ - 2*‖(EuclideanSpace.equiv ι ℂ).symm h‖)]
  have hp : 0 ≤ Q X W := by linarith only [score637 hx W,sq_nonneg ‖(EuclideanSpace.equiv ι ℂ).symm W‖]
  linarith only [mul_le_mul_of_nonneg_left hs' (sub_nonneg.mpr hr.le),hp,score637 hx W,
    mul_nonneg hz (sq_nonneg ‖(EuclideanSpace.equiv ι ℂ).symm W‖),base637 hc h]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.square637
#print axioms Erdos366.Skeleton.Neutral.contract637
#print axioms Erdos366.Skeleton.Neutral.score637
#print axioms Erdos366.Skeleton.Neutral.base637
#print axioms Erdos366.Skeleton.Neutral.shift637
