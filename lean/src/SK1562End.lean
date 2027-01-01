import SK1562Area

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

theorem layers1562 (sep : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (D i : Set ℝ) (D j : Set ℝ)) (hh : 0 ≤ h)
    (o : B → ℕ) (m : ℕ) (ho : ∀ i ∈ F, o i ≤ m) :
    (∑ k ∈ range m, ∫ t, Erdos366.Sep.high (F.filter fun i => k < o i)
      (fun i => (D i).up 0 h) t ∂logHaar) = h * ∑ i ∈ F, o i * (D i).len := by
  calc
    _ = ∑ k ∈ range m, ∑ i ∈ F, if k < o i then (D i).len*h else 0 := by
      refine sum_congr rfl fun k _ => ?_
      exact (area1562 _ D h (fun i hi j hj => sep i (mem_filter.mp hi).1
        j (mem_filter.mp hj).1) hh).trans (sum_filter ..)
    _ = _ := by
      rw [sum_comm,mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have e : ((range m).filter fun k => k < o i) = range (o i) := by
        ext k
        simp only [mem_filter,mem_range,and_iff_right_iff_imp]
        exact fun h => lt_of_lt_of_le h (ho i hi)
      rw [← sum_filter,e,sum_const,card_range,nsmul_eq_mul]
      ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.layers1562
