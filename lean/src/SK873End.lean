import SK872End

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
set_option maxHeartbeats 5400000
set_option maxRecDepth 29000
variable {K D B : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (g : D → Gal(K/ℚ)) (φ : K →+* ℂ) (I : D → Band) (κ : ℝ)

def cross873 (i j : D) :=
  let X := endpoints837 κ (I i)
  let Y := endpoints837 κ (I j)
  if i = j then (0:ℝ) else if g i = g j then rawBetween X Y
    else if g i = partner φ (g j) then rawBetween X (rev871 Y) else 0

theorem orient873 (i : D) :
    oriented843 I (sign872 g φ) κ i =
      if rep870 (partner φ) (g i) ≠ g i then rev871 (endpoints837 κ (I i))
        else endpoints837 κ (I i) := by
  unfold oriented843
  by_cases h : sign872 g φ i
  · rw [ite_eq_left h]
    unfold sign872 key872 at h
    rw [ite_eq_left h]
    rfl
  rw [ite_eq_right h]
  unfold sign872 key872 at h
  rw [ite_eq_right h]

theorem pair873 (i j : B × D) :
    (if i = j then (0:ℝ) else if index872 g φ i = index872 g φ j then
      rawBetween (oriented843 (fun z : B × D => I z.2) (fun z => sign872 g φ z.2) κ i)
        (oriented843 (fun z : B × D => I z.2) (fun z => sign872 g φ z.2) κ j)
      else 0) = if i.1 = j.1 then cross873 g φ I κ i.2 j.2 else 0 := by
  simp only [keyEq872]
  have e (t : B × D) :
      oriented843 (fun z : B × D => I z.2) (fun z => sign872 g φ z.2) κ t =
        oriented843 I (sign872 g φ) κ t.2 := rfl
  rw [e,e,orient873,orient873]
  by_cases h : i.1 = j.1
  · rw [ite_eq_left h]
    by_cases hj : i.2 = j.2
    · rw [ite_eq_left (Prod.ext h hj),cross873,ite_eq_left hj]
    rw [ite_eq_right (show i ≠ j from fun t => hj (congrArg Prod.snd t)),cross873,ite_eq_right hj]
    simp only [h,true_and,key872]
    exact compare871 _ (partner_involutive φ) _ _ _ _
  rw [ite_eq_right h,ite_eq_right (show i ≠ j from fun t => h (congrArg Prod.fst t)),
    ite_eq_right (fun he => h he.1)]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cross873
#print axioms Erdos366.Skeleton.Neutral.orient873
#print axioms Erdos366.Skeleton.Neutral.pair873
