import SK1562End
import AA19Approx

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
variable {B : Type} (F : Finset B) (D : B → Band) (h : B → ℝ)

theorem allowed1667 (A : Finset B) (ha : A ⊆ F)
    (sep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (D i : Set ℝ) (D j : Set ℝ))
    (t : ℝ) :
    (∑ i ∈ A, (D i).up 0 (h i) t) ≤
      Erdos366.Sep.high F (fun i => (D i).up 0 (h i)) t := by
  have nn (i : B) : 0 ≤ (D i).up 0 (h i) t := by
    by_cases ht : t ∈ D i
    · rw [Band.up_of_mem _ _ _ ht]
      exact le_max_left _ _
    · rw [Band.up_of_notMem _ _ _ ht]
  rcases F.eq_empty_or_nonempty with he | he
  · subst F
    have hA := Finset.subset_empty.mp ha
    simp [hA,Erdos366.Sep.high]
  rw [Erdos366.Sep.high,dite_eq_left he,Finset.sup'_apply]
  by_cases atT : ∃ i ∈ A, t ∈ D i
  · obtain ⟨i,hi,ht⟩ := atT
    rw [sum_eq_single_of_mem i hi]
    · exact le_sup' (fun j => (D j).up 0 (h j) t) (ha hi)
    intro j hj hji
    exact (D j).up_of_notMem _ _ (fun u => Set.disjoint_left.mp (sep j hj i hi hji) u ht)
  · obtain ⟨i,hi⟩ := he
    rw [sum_eq_zero (fun j hj => (D j).up_of_notMem 0 (h j) (fun ht => atT ⟨j,hj,ht⟩))]
    exact (nn i).trans (le_sup' (fun j => (D j).up 0 (h j) t) hi)

theorem area1667 (A : Finset B) (ha : A ⊆ F) (hh : ∀ i ∈ A, 0 ≤ h i)
    (sep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (D i : Set ℝ) (D j : Set ℝ)) :
    (∑ i ∈ A, (D i).len * h i) ≤
      ∫ t, Erdos366.Sep.high F (fun i => (D i).up 0 (h i)) t ∂logHaar := by
  have hw (i : B) := (D i).window_up 0 (h i)
  have hi (i : B) : Integrable ((D i).up 0 (h i)) logHaar := by
    simpa only [sub_zero] using (hw i).logIntegrable
  have hm : Integrable (Erdos366.Sep.high F (fun i => (D i).up 0 (h i))) logHaar := by
    simpa only [sub_zero] using (Erdos366.Cells.high_window F _ hw).logIntegrable
  have hc := integral_mono (integrable_finsetSum A (fun i _ => hi i)) hm
    (allowed1667 F D h A ha sep)
  rw [integral_finsetSum A (fun i _ => hi i)] at hc
  refine le_trans (le_of_eq (sum_congr rfl ?_)) hc
  intro i h₁
  simpa only [sub_zero,max_eq_right (hh i h₁)] using ((D i).integral_up 0 (h i)).symm

theorem layers1667 (m : ℕ) (o : B → ℕ) (A : ℕ → Finset B)
    (ha : ∀ k < m, A k ⊆ F.filter fun i => k < o i)
    (hh : ∀ i ∈ F, 0 ≤ h i)
    (sep : ∀ k < m, ∀ i ∈ A k, ∀ j ∈ A k, i ≠ j → Disjoint (D i : Set ℝ) (D j : Set ℝ)) :
    (∑ k ∈ range m, ∑ i ∈ A k, (D i).len * h i) ≤
      ∑ k ∈ range m, ∫ t, Erdos366.Sep.high (F.filter fun i => k < o i)
        (fun i => (D i).up 0 (h i)) t ∂logHaar := by
  refine sum_le_sum fun k hk => ?_
  have h₀ := mem_range.mp hk
  exact area1667 _ D h (A k) (ha k h₀)
    (fun i h₁ => hh i (mem_filter.mp (ha k h₀ h₁)).1) (sep k h₀)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.allowed1667
#print axioms Erdos366.Skeleton.Neutral.area1667
#print axioms Erdos366.Skeleton.Neutral.layers1667
