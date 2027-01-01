import SK597End
import SK593End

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


open WindowPrice Finset
open scoped BigOperators
set_option maxHeartbeats 5600000
set_option maxRecDepth 23000
variable (p : Plan d G)

omit [IsGalois ℚ E] in
def mass598 (j : rows597 d p) := (p.tag j.2.2.val).mass

omit [IsGalois ℚ E] in
def mean598 (j : rows597 d p) := squareMean d p j.1 (.inl j.2.1) j.2.2.val + 1

omit [IsGalois ℚ E] in
def sample598 (z : batch597 d p) (x : Assign d p (onX d)) : E :=
  sample592 d p z.1.2.2.val (z.1.1,z.1.2.1,z.2) x

omit [IsGalois ℚ E] in
theorem batch598 (j : rows597 d p) :
    (∑ b : Fin (batch G), mass598 d p j *
        (𝔼 φ : E →+* ℂ, 𝔼 x, (‖φ (sample598 d p (j,b) x)‖^2+1))) =
      (batch G:ℝ) * (mass598 d p j * mean598 d p j) := by
  rw [← Finset.mul_sum]
  have hh := mean593 d p j.2.2.val j.1 j.2.1
  exact (congrArg (mass598 d p j * ·) hh).trans (mul_left_comm _ _ _)

omit [IsGalois ℚ E] in
theorem pool598 (Y : ℝ)
    (hcap : (∑ j, mass598 d p j * mean598 d p j) ≤ (∑ j, mass598 d p j) * Y^2) :
    (∑ z : batch597 d p, mass598 d p z.1 *
      (𝔼 φ : E →+* ℂ, 𝔼 x, (‖φ (sample598 d p z x)‖^2+1))) ≤
      (∑ z : batch597 d p, mass598 d p z.1)*Y^2 := by
  have hw (j : rows597 d p) : (∑ _ : Fin (batch G), mass598 d p j) =
      (batch G : ℝ) * mass598 d p j := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  simp only [batch598,hw]
  rw [← Finset.mul_sum,← Finset.mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left hcap (batch_pos G).le

omit [IsGalois ℚ E] in
theorem cap598 (Y : ℝ) (h : ∀ j, mean598 d p j ≤ Y^2) :
    (∑ j, mass598 d p j * mean598 d p j) ≤ (∑ j, mass598 d p j) * Y^2 := by
  rw [Finset.sum_mul]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (p.tag j.2.2.val).mass_pos.le

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.mass598
#print axioms Erdos366.Skeleton.Neutral.mean598
#print axioms Erdos366.Skeleton.Neutral.sample598
#print axioms Erdos366.Skeleton.Neutral.batch598
#print axioms Erdos366.Skeleton.Neutral.pool598
#print axioms Erdos366.Skeleton.Neutral.cap598
