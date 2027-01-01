import V68Joint
import SK175Selected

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


open MeasureTheory Finset Erdos366.Sep OAI.NumberTheory.Beal.Profile
variable {B : Type} (F : Finset B) (D : B → Band) (h : ℝ)

theorem maximum1562 (sep : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (D i : Set ℝ) (D j : Set ℝ)) :
    Erdos366.Sep.high F (fun i => (D i).up 0 h) = fun t => ∑ i ∈ F, (D i).up 0 h t := by
  funext t
  rcases F.eq_empty_or_nonempty with hF|hF
  · subst F
    simp [Erdos366.Sep.high]
  rw [Erdos366.Sep.high,dite_eq_left hF,Finset.sup'_apply]
  have nn (i : B) : 0 ≤ (D i).up 0 h t := by
    by_cases ht : t ∈ D i
    · rw [Band.up_of_mem _ _ _ ht]
      exact le_max_left _ _
    · rw [Band.up_of_notMem _ _ _ ht]
  refine le_antisymm (Finset.sup'_le _ _ (fun i hi =>
    single_le_sum (f := fun j => (D j).up 0 h t) (fun j _ => nn j) hi)) ?_
  by_cases atT : ∃ i ∈ F, t ∈ D i
  · obtain ⟨i,hi,ht⟩ := atT
    rw [sum_eq_single_of_mem i hi]
    · exact le_sup' (fun j => (D j).up 0 h t) hi
    intro j hj hji
    exact (D j).up_of_notMem _ _ (fun h => Set.disjoint_left.mp (sep j hj i hi hji) h ht)
  · obtain ⟨i,hi⟩ := hF
    rw [sum_eq_zero (fun j hj => (D j).up_of_notMem 0 h
      (show t ∉ D j from fun ht => atT ⟨j,hj,ht⟩))]
    exact (nn i).trans (le_sup' (fun j => (D j).up 0 h t) hi)

theorem area1562 (sep : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (D i : Set ℝ) (D j : Set ℝ)) (hh : 0 ≤ h) :
    ∫ t, Erdos366.Sep.high F (fun i => (D i).up 0 h) t ∂logHaar = ∑ i ∈ F, (D i).len * h := by
  rw [maximum1562 F D h sep,integral_finsetSum]
  · refine sum_congr rfl fun i _ => ?_
    simpa only [sub_zero,max_eq_right hh] using (D i).integral_up 0 h
  · intro i _
    simpa only [sub_zero] using ((D i).window_up 0 h).logIntegrable

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.maximum1562
#print axioms Erdos366.Skeleton.Neutral.area1562
