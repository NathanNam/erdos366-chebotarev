import SK241Allowance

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


open Real
set_option maxHeartbeats 2700000

theorem refinement801 {y H h : ℝ} (hy : 0 < y) (hh : 0 ≤ h)
    (hH : h ≤ 2 * H) (hr : 4*h ≤ y) :
    ∃ Z : ℝ, 0 < Z ∧ y^2 + h * (sqrt (2*Z^2 + h^2) + h) ≤ Z^2 ∧
      Z^2 ≤ y^2 + jointConstant * H * y := by
  let Z := sqrt (y^2 + 2*h*y)
  have hz : 0 < Z := sqrt_pos.mpr (by positivity)
  have he : Z^2 = y^2 + 2*h*y := sq_sqrt (by positivity)
  have h₀ : 0 ≤ H := by linarith only [hh,hH]
  have hl : sqrt (2*Z^2 + h^2) ≤ 2*y-h := by
    apply (sqrt_le_iff).mpr
    rw [he]
    exact ⟨by linarith only [hr,hy],by linarith only [mul_le_mul_of_nonneg_right hr hy.le]⟩
  refine ⟨Z,hz,?_,?_⟩
  · linarith only [he,mul_le_mul_of_nonneg_left hl hh]
  · have he₁ : 2*h ≤ jointConstant * H := by
      linarith only [hH,mul_le_mul_of_nonneg_right constantLower241.le h₀]
    rw [he]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right he₁ hy.le)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.refinement801
