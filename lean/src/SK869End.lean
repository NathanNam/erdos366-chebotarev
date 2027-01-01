import SK859End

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
set_option maxHeartbeats 4700000
set_option maxRecDepth 27000
variable {C D : Type} [Fintype D] [Fintype C] [DecidableEq C]
    (u : D → C)
local notation "F[" i "]" => {j : D // u j = i}

theorem within869 (f : D → D → ℝ) :
    (∑ i : C, ∑ j : F[i], ∑ k : F[i], f j.val k.val) =
      ∑ j : D, ∑ k : D, if u j = u k then f j k else 0 := by
  rw [← split859 u (fun j => ∑ k : D, if u j = u k then f j k else 0)]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← split859 u (fun k => if u j.val = u k then f j.val k else 0)]
  symm
  rw [sum_eq_single i]
  · refine sum_congr rfl fun k _ => ?_
    rw [ite_eq_left (j.property.trans k.property.symm)]
  · intro g _ h
    exact sum_eq_zero fun k _ => ite_eq_right (fun he => h (k.property.symm.trans
      (he.symm.trans j.property)))
  simp

def pairs869 (I : D → Band) (N : D → Prop) (κ : ℝ) :=
  ((∑ j, rawOne (endpoints837 κ (I j))) -
    (∑ j, ∑ k, if j = k then 0 else if u j = u k then
      rawBetween (oriented843 I N κ j) (oriented843 I N κ k) else 0)/2)/2

theorem flat869 (I : D → Band) (N : D → Prop) (κ : ℝ) :
    fiberFee859 I κ u N = pairs869 u I N κ := by
  let f := fun j k : D => if j = k then (0 : ℝ) else
    rawBetween (oriented843 I N κ j) (oriented843 I N κ k)
  unfold fiberFee859 fee843 pairs869
  rw [← sum_div,sum_sub_distrib,← sum_div,split859 u (fun j => rawOne (endpoints837 κ (I j)))]
  refine congrArg (fun r : ℝ => ((∑ j, rawOne (endpoints837 κ (I j))) - r/2)/2) ?_
  refine Eq.trans ?_ ((within869 u f).trans ?_)
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    by_cases h : j = k
    · simp [f,h]
    have hne : j.val ≠ k.val := fun e => h (Subtype.ext e)
    simp only [ite_eq_right h,f,ite_eq_right hne,oriented843]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  by_cases h : j = k <;> simp [f,h]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.within869
#print axioms Erdos366.Skeleton.Neutral.pairs869
#print axioms Erdos366.Skeleton.Neutral.flat869
