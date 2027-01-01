import SK1051End
import SK662End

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


open Real Finset Sensor Profile Erdos366.Chain
variable {I D : Type} [Fintype D] [DecidableEq D]
    {bs : List (Link I D)} {e : D → I}
    (hb : Function.Bijective (Erdos366.Affine.label bs e))
set_option maxHeartbeats 1100000
set_option maxRecDepth 33000

def labeled1052 (w : Fin (bs.length+1) → D → ℝ) :=
  assemble662 hb (w 0) (fun j => w j.succ)

theorem first1052 (w : Fin (bs.length+1) → D → ℝ) (i : D) :
    labeled1052 hb w (e i) = w 0 i :=
  label662 hb (w 0) (fun j => w j.succ) (.inl i)

theorem successor1052 (w : Fin (bs.length+1) → D → ℝ) (j : Fin bs.length) (i : D) :
    labeled1052 hb w ((bs.get j).e i) = w j.succ i :=
  label662 hb (w 0) (fun j => w j.succ) (.inr (j,i))

theorem separate1052 (l w : Fin (bs.length+1) → D → ℝ) (G : ℝ)
    (hl : ∀ j : Fin bs.length, (bs.get j).l = l j.succ)
    (hw : ∀ k i, G ≤ w k i)
    (ho : ∀ k i j, l k i < l k j → w k i + G ≤ w k j) :
    let a := labeled1052 hb w
    (∀ i, G ≤ a i) ∧ (∀ i k, l 0 i < l 0 k → a (e i) + G ≤ a (e k)) ∧
      ∀ u ∈ bs, ∀ i k, u.l i < u.l k → a (u.e i) + G ≤ a (u.e k) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro i
    obtain ⟨j,rfl⟩ := hb.surjective i
    rcases j with k | ⟨j,k⟩
    · exact (hw 0 k).trans_eq (first1052 hb w k).symm
    · exact (hw j.succ k).trans_eq (successor1052 hb w j k).symm
  · intro i k h
    rw [first1052,first1052]
    exact ho 0 i k h
  · intro u hu i k h
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hu
    rw [hl] at h
    rw [successor1052,successor1052]
    exact ho _ i k h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.labeled1052
#print axioms Erdos366.Skeleton.Neutral.first1052
#print axioms Erdos366.Skeleton.Neutral.successor1052
#print axioms Erdos366.Skeleton.Neutral.separate1052
