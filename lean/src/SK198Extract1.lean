import SK182Within
import AM21Reindex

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Erdos366.Layer Erdos366.Flag Erdos366.BlockFlag Erdos366.Split
open Erdos366.HeadBlock Erdos366.TwoBlocks Erdos366.ManyBlocks
open Global366.Jet OAI.NumberTheory.Beal.Jets
variable {A ι : Type} [CommRing A] {k m a : ℕ}

/-- The last block occupies exactly the appended columns, also if it
has width zero. -/
def lastCols198 (B : Erdos366.ManyBlocks.Plan k m) (w : Fin a → ℝ) :
    Fin a ≃ {i // owner (B.snoc w) i = k} :=
  Equiv.ofBijective (fun i => ⟨Fin.natAdd m i, by simp [owner]⟩) (by
    constructor
    · intro i j h
      exact Fin.ext (Nat.add_left_cancel (congrArg (fun z => z.val.val) h))
    · rintro ⟨i,hi⟩
      revert hi
      refine Fin.addCases (fun x hx => ?_) (fun y _ => ⟨y,rfl⟩) i
      rw [owner,Fin.append_left] at hx
      exact ((read_depth B 0 x).1.ne hx).elim)

/-- Prefix columns inherit the original labels. -/
def firstCols198 (B : Erdos366.ManyBlocks.Plan k m) (w : Fin a → ℝ)
    (j : ℕ) (hj : j < k) :
    {i // owner B i = j} ≃ {i // owner (B.snoc w) i = j} :=
  Equiv.ofBijective (fun i => ⟨Fin.castAdd a i.val, by simp [owner,i.property]⟩) (by
    constructor
    · intro i z h
      exact Subtype.ext (Fin.ext (congrArg (fun t => t.val.val) h))
    · rintro ⟨i,hi⟩
      revert hi
      refine Fin.addCases (fun x hx => ?_) (fun y hy => ?_) i
      · rw [owner,Fin.append_left] at hx
        exact ⟨⟨x,hx⟩,rfl⟩
      · rw [owner,Fin.append_right] at hy
        exact (hj.ne hy.symm).elim)

/-- In the sole block the row-index projection is bijective. -/
def onlyRows198 (r : ι → ℕ) (hr : ∀ i, r i = 0) : {i // r i = 0} ≃ ι :=
  ⟨Subtype.val, fun i => ⟨i,hr i⟩,fun _ => rfl,fun _ => rfl⟩

/-- Literal restriction to rows labelled k and the recursive Boolean
test select the same occurrences, including repetitions of the same slot. -/
def lastRows198 (r : ι → ℕ) (k : ℕ) :
    {i // r i = k} ≃ Side (testLast k r) true :=
  ⟨fun i => ⟨i.val,decide_eq_true i.property⟩,
    fun i => ⟨i.val,of_decide_eq_true i.property⟩,fun _ => rfl,fun _ => rfl⟩

/-- Restricting to an earlier label commutes with dropping the last block. -/
def firstRows198 (r : ι → ℕ) (j : ℕ) (hj : j < k) :
    {i // r i = j} ≃ {i : Side (testLast k r) false // (r ∘ Subtype.val) i = j} :=
  ⟨fun i => ⟨⟨i.val,by simp only [testLast,i.property,decide_eq_false_iff_not,hj.ne,not_false_eq_true]⟩,
    i.property⟩,fun i => ⟨i.val.val,i.property⟩,fun _ => rfl,fun _ => rfl⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.lastCols198
#print axioms Erdos366.Skeleton.Neutral.firstCols198
#print axioms Erdos366.Skeleton.Neutral.onlyRows198
#print axioms Erdos366.Skeleton.Neutral.lastRows198
#print axioms Erdos366.Skeleton.Neutral.firstRows198
