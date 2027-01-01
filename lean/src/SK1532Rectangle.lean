import SK266End
import BQ78Read
import BO78Finish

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


open Erdos366.CollisionGate Erdos366.BatchGate

omit [IsGalois ℚ E] in
theorem ontoRectangle1532 {b r : ℕ} (hr : r ≤ b) (H p : ℕ) :
    Function.Surjective (observe (E := E) hr H p) := by
  rintro ⟨a,c⟩
  have surj (m : ℕ) : Function.Surjective (lowMap (E := E) m) :=
    Ideal.Quotient.mk_surjective
  choose u hu using fun i => surj (H*p) (a i)
  choose w hw using fun j => surj H (c j)
  let x : Fin b → 𝓞 E := fun i =>
    if e : i.val < r then u ⟨i.val,e⟩ else w ⟨i.val-r,by omega⟩
  refine ⟨x,Prod.ext ?_ ?_⟩
  · funext i
    change lowMap (H*p) (x (i.castLE hr)) = a i
    have h : (i.castLE hr).val < r := i.isLt
    dsimp only [x]
    rw [dite_eq_left h]
    have e : (⟨(i.castLE hr).val,h⟩ : Fin r) = i := Fin.ext rfl
    rw [e,hu]
  · funext i
    change lowMap H (x (later hr i)) = c i
    have h : ¬ (later hr i).val < r := Nat.not_lt.mpr (Nat.le_add_right r i.val)
    dsimp only [x]
    rw [dite_eq_right h]
    have e : (⟨(later hr i).val - r,by omega⟩ : Fin (b-r)) = i :=
      Fin.ext (Nat.add_sub_cancel_left r i.val)
    rw [e,hw]

omit [IsGalois ℚ E] in
theorem cardRectangle1532 (E : Type) [Field E] [NumberField E] {b r : ℕ} (hr : r ≤ b)
    (H p : ℕ) [Fact p.Prime] :
    Nat.card ((Fin r → Res E (H*p)) × (Fin (b-r) → Res E H)) = Erdos366.BatchGate.total E H p b r := by
  let V := Fin (Module.finrank ℤ (𝓞 E))
  have hv : Fintype.card V = Module.finrank ℤ (𝓞 E) := Fintype.card_fin _
  exact (Erdos366.CollisionGate.label_card E hv hr H p).symm.trans
    (Erdos366.BatchGate.index_card V hv H p b r)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.ontoRectangle1532
#print axioms Erdos366.Skeleton.Neutral.cardRectangle1532
