import SK781End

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


open Finset
set_option maxHeartbeats 2700000
set_option maxRecDepth 20000
variable {H D : Type} [Fintype H] [Fintype D]

theorem restricted782 {I : Type} [Fintype I] [DecidableEq I]
    (S T : Finset I) (f : I → I → ℝ) :
    (∑ i ∈ S, ∑ j ∈ T, f i j) =
      ∑ i, ∑ j, if i ∈ S ∧ j ∈ T then f i j else 0 := by
  have h : (∑ i ∈ S, ∑ j ∈ T, f i j) =
      ∑ i, if i ∈ S then ∑ j ∈ T, f i j else 0 := by
    rw [← sum_filter (p:=fun i => i ∈ S)]
    simp
  rw [h]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi]
    simp only [hi,true_and]
    rw [← sum_filter]
    simp
  · simp [hi]

variable (z : H → ℝ) (l u : D → ℝ)

def left782 (m n : H) := univ.filter (fun i => u i ≤ min (z m) (z n))
def right782 (m n : H) := univ.filter (fun j => max (z m) (z n) ≤ l j)

theorem reorder782 (f : D → D → H → H → ℝ) :
    (∑ i, ∑ j, ∑ m ∈ cuts781 z (u i) (l j), ∑ n ∈ cuts781 z (u i) (l j), f i j m n) =
      ∑ m, ∑ n, ∑ i ∈ left782 z u m n, ∑ j ∈ right782 z l m n, f i j m n := by
  classical
  let B (p : D × D) (q : H × H) :=
    if q.1 ∈ cuts781 z (u p.1) (l p.2) ∧ q.2 ∈ cuts781 z (u p.1) (l p.2)
    then f p.1 p.2 q.1 q.2 else 0
  have hs : (∑ p, ∑ q, B p q) = ∑ q, ∑ p, B p q := sum_comm
  simp only [Fintype.sum_prod_type,B] at hs
  refine Eq.trans ?_ (hs.trans ?_)
  · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => restricted782 _ _ (f i j)
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  rw [restricted782 (left782 z u m n) (right782 z l m n)]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [cuts781,mem_filter,mem_univ,true_and,left782,right782,le_min_iff,max_le_iff]
  split_ifs <;> first | rfl | tauto

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.restricted782
#print axioms Erdos366.Skeleton.Neutral.left782
#print axioms Erdos366.Skeleton.Neutral.right782
#print axioms Erdos366.Skeleton.Neutral.reorder782
