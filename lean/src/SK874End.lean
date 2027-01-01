import SK873End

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


open Finset Erdos366.Register
set_option maxHeartbeats 5200000
set_option maxRecDepth 26000
variable {K D : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Fintype D] (g : D → Gal(K/ℚ)) (φ : K →+* ℂ) (I : D → Band) (κ : ℝ)

def raw874 :=
  ((∑ i, rawOne (endpoints837 κ (I i))) - (∑ i, ∑ j, cross873 g φ I κ i j)/2)/2

theorem diagonal874 {B : Type} [Fintype B] (f : D → D → ℝ) :
    (∑ i : B × D, ∑ j : B × D, if i.1 = j.1 then f i.2 j.2 else 0) =
      (Fintype.card B : ℝ) * ∑ i, ∑ j, f i j := by
  rw [Fintype.sum_prod_type]
  have h (b : B) (i : D) :
      (∑ j : B × D, if b = j.1 then f i j.2 else 0) = ∑ j, f i j := by
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    simp
  simp only [h,sum_const,card_univ,nsmul_eq_mul]

theorem batch874 (B : Type) [Fintype B] :
    fiberFee859 (fun z : B × D => I z.2) κ (index872 g φ) (fun z => sign872 g φ z.2) =
    (Fintype.card B : ℝ) * raw874 g φ I κ := by
  rw [flat869,pairs869]
  have hp : (∑ i : B × D, ∑ j : B × D, if i = j then (0:ℝ) else
      if index872 g φ i = index872 g φ j then
        rawBetween (oriented843 (fun z : B × D => I z.2) (fun z => sign872 g φ z.2) κ i)
          (oriented843 (fun z : B × D => I z.2) (fun z => sign872 g φ z.2) κ j)
      else 0) = (Fintype.card B : ℝ) * ∑ i, ∑ j, cross873 g φ I κ i j := by
    rw [← diagonal874]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => pair873 g φ I κ i j
  have h1 : (∑ j : B × D, rawOne (endpoints837 κ (I j.2))) =
      (Fintype.card B : ℝ) * ∑ i, rawOne (endpoints837 κ (I i)) := by
    simp only [Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul]
  rw [h1,raw874]
  refine Eq.trans ?_ ((congrArg (fun r : ℝ =>
    ((Fintype.card B : ℝ) * (∑ i, rawOne (endpoints837 κ (I i))) - r/2)/2) hp).trans (by ring))
  refine congrArg (fun r : ℝ =>
    ((Fintype.card B : ℝ) * (∑ i, rawOne (endpoints837 κ (I i))) - r/2)/2) ?_
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases e : i = j <;> by_cases h : index872 g φ i = index872 g φ j <;> simp [e,h]

theorem scale874 (B : Type) [Fintype B] :
    mass843 (fun z : B × D => I z.2) κ = (Fintype.card B : ℝ) * mass843 I κ := by
  simp only [mass843,Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.raw874
#print axioms Erdos366.Skeleton.Neutral.diagonal874
#print axioms Erdos366.Skeleton.Neutral.batch874
#print axioms Erdos366.Skeleton.Neutral.scale874
