import SK229Sort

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



variable {Z H : Type} [Fintype Z] [PartialOrder H] (key : Z → H)

/-- Order the actual coordinates, including the entire batch of
any strict predecessor before any coordinate in its successor. -/
theorem batchOrder229 (hk : Function.Injective key) (B : ℕ) (z : Z → ℝ)
    (hz : ∀ i j, key i ≤ key j → z j ≤ z i) :
    ∃ ord : (Z × Fin B) ≃ Fin (Fintype.card (Z × Fin B)),
      (∀ i j, key i.1 < key j.1 → ord i < ord j) ∧
      Antitone (fun k => z (ord.symm k).1) := by
  let f : Z × Fin B → H ×ₗ Fin B := fun x => toLex (key x.1,x.2)
  have hi : Function.Injective f := by
    intro i j h
    have he : (key i.1,i.2) = (key j.1,j.2) := toLex.injective h
    exact Prod.ext (hk (congrArg Prod.fst he)) (congrArg (fun x : H × Fin B => x.2) he)
  let : PartialOrder (Z × Fin B) := PartialOrder.lift f hi
  have ha : Antitone (fun i : Z × Fin B => z i.1) := by
    intro i j h
    exact hz _ _ (Prod.Lex.toLex_le_toLex'.mp (show f i ≤ f j from h)).1
  obtain ⟨ord,ho,ht⟩ := sorted229 _ ha
  refine ⟨ord,fun i j h => ho ?_,ht⟩
  exact Prod.Lex.left _ _ h


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.batchOrder229
