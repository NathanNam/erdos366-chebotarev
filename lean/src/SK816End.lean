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


open Finset Real
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

def H816 (x : ℝ) := (1 - eulerMascheroniConstant)*x + x * log x

theorem diagonal816 {a b : ℝ} (h : a ≤ b) :
    rawOne (a,b) + rawBetween (a,b) (a,b) / 2 = H816 b - H816 a := by
  simp only [rawOne,rawBetween,H816,sub_self,abs_zero,zero_mul,
    abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
  ring

variable {I : Type} [DecidableEq I] (S : Finset I) (D : I → ℝ × ℝ) (A : I → I → ℝ)

theorem complete816 (hw : ∀ i ∈ S, (D i).1 ≤ (D i).2)
    (hd : ∀ i ∈ S, A i i = rawBetween (D i) (D i)) :
    ((∑ i ∈ S, rawOne (D i)) -
      (∑ i ∈ S, ∑ j ∈ S, if i = j then 0 else A i j)/2)/2 =
    ((∑ i ∈ S, (H816 (D i).2 - H816 (D i).1)) -
      (∑ i ∈ S, ∑ j ∈ S, A i j)/2)/2 := by
  have h₁ : (∑ i ∈ S, ∑ j ∈ S, if i = j then 0 else A i j) =
      (∑ i ∈ S, ∑ j ∈ S, A i j) - ∑ i ∈ S, A i i := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    have he (j) : (if i = j then 0 else A i j) = A i j - (if i = j then A i i else 0) := by
      by_cases e : i = j <;> simp [e]
    simp only [he,sum_sub_distrib,sum_ite_eq,ite_eq_left hi]
  have h₂ : (∑ i ∈ S, (H816 (D i).2 - H816 (D i).1)) =
      (∑ i ∈ S, rawOne (D i)) + (∑ i ∈ S, A i i)/2 := by
    rw [sum_div,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [hd i hi]
    exact (diagonal816 (hw i hi)).symm
  rw [h₁,h₂]
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.H816
#print axioms Erdos366.Skeleton.Neutral.diagonal816
#print axioms Erdos366.Skeleton.Neutral.complete816
