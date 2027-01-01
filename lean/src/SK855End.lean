import SK825End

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


open Finset Real Erdos366.Register
open scoped BigOperators
set_option maxHeartbeats 3900000
set_option maxRecDepth 21000

def total855 (R y H Z A M : ℝ) := A + R/2 * log (y^2 + jointConstant*H*y) +
    (R + M - R*y^2)/(2*Z^2)

theorem sum855 {C : Type} [Fintype C] {k : C → ℕ} (s : ∀ i, Spacing.Data (k i+1))
    (y H Z : ℝ) (V : C → ℝ) :
    (∑ i, rate822 (s i) y H Z (V i)) =
      total855 (∑ i, (s i).r) y H Z (∑ i, interaction802 (s i)) (∑ i, (s i).r * V i) := by
  unfold total855
  rw [sum_div, sum_mul,sum_mul,← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib,
    sum_div,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold rate822
  ring

theorem average855 {I : Type} [Fintype I] [Nonempty I] {R y H Z : ℝ} (A M : I → ℝ)
    (hv : R + (𝔼 i, M i) ≤ R*y^2) :
    (𝔼 i, total855 R y H Z (A i) (M i)) ≤
      (𝔼 i, A i) + R/2 * log (y^2 + jointConstant*H*y) := by
  unfold total855
  rw [expect_add_distrib,expect_add_distrib,Fintype.expect_const,← expect_div,
    expect_sub_distrib,expect_add_distrib,Fintype.expect_const,Fintype.expect_const]
  exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hv) (by positivity))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.total855
#print axioms Erdos366.Skeleton.Neutral.sum855
#print axioms Erdos366.Skeleton.Neutral.average855
