import SK1495End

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


variable {A B : Type} (z : B) (f : A → B) (t : List A)

/-- The newest entry is at the head of the history. Its chronological position
is the first vacant index of the earlier history. -/
def past1497 (i : ℕ) : B :=
  (t.reverse[i]?.map f).getD z

theorem pastInsert1497 (x : A) :
    past1497 z f t t.length = z ∧ past1497 z f (x::t) t.length = f x ∧
    ∀ i, i ≠ t.length → past1497 z f (x::t) i = past1497 z f t i := by
  unfold past1497
  rw [List.reverse_cons]
  refine ⟨?_,?_,?_⟩
  · rw [List.getElem?_eq_none (by simp)]
    rfl
  · rw [List.getElem?_append_right (by simp),List.length_reverse,Nat.sub_self]
    rfl
  intro i hi
  rcases lt_or_gt_of_ne hi with hl|hg
  · rw [List.getElem?_append_left (by simpa using hl)]
  · rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by simpa using hg.le)]

theorem pastCases1497 (i : ℕ) :
    past1497 z f t i = z ∨ ∃ x, past1497 z f t i = f x := by
  unfold past1497
  cases t.reverse[i]? with
  | none => exact .inl rfl
  | some a => exact .inr ⟨a,rfl⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.past1497
#print axioms Erdos366.Skeleton.Neutral.pastInsert1497
#print axioms Erdos366.Skeleton.Neutral.pastCases1497
