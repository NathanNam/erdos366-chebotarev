import SK1599End
import SK1594End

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


open Global366.GainLink.Packet
open scoped BigOperators NumberField
omit [IsGalois ℚ E]

local notation "Y₀" => Extra (Padded d)

def index1604 : Fin (Count d) ⊕ Y₀ ≃ Fin (Fintype.card (Alphabet d ⊕ Y₀)) :=
  finSumFinEquiv.trans (finCongr (by
    rw [show Fintype.card (Alphabet d ⊕ Y₀) = Count d + Fintype.card Y₀ from Fintype.card_sum]
    exact congrArg (Count d + ·) (Fintype.card_fin _).symm))

@[simp]
theorem left1604 (i j : Fin (Count d)) :
    index1604 d (.inl i) < index1604 d (.inl j) ↔ i < j := Iff.rfl

@[simp]
theorem right1604 (i j : Y₀) :
    index1604 d (.inr i) < index1604 d (.inr j) ↔ i < j := by
  change Count d + i.val < Count d + j.val ↔ i.val < j.val
  exact Nat.add_lt_add_iff_left

@[simp]
theorem apart1604 (i : Fin (Count d)) (j : Y₀) :
    index1604 d (.inl i) < index1604 d (.inr j) := by
  change i.val < Count d + j.val
  exact i.isLt.trans_le (Nat.le_add_right _ _)

def silent1604 : Tail (Padded d) (Coord n S) ⊕ Y₀ → Alphabet d ⊕ Y₀ :=
  Sum.elim (fun c => Sum.inl (Sum.inr c)) Sum.inr

theorem silentMark1604 (c : Tail (Padded d) (Coord n S) ⊕ Y₀)
    (a : ℕ) (g : Gal(E/ℚ)) (u : ℝ) :
    ¬ a+1 ≤ Sum.elim (marks242 d) (fun _ : Y₀ => 0) (silent1604 d c) g u := by
  cases c <;> exact Nat.not_succ_le_zero _

theorem silentRow1604 (W : Rows d) (U : Matrix (Fin (Count d)) Y₀ (𝓞 E))
    (j : Fin (Count d)) (c : Tail (Padded d) (Coord n S) ⊕ Y₀) :
    appendCols W U j (silent1604 d c) =
      appendCols (W.submatrix id (Sum.inr : Tail (Padded d) (Coord n S) → _)) U j c := by
  cases c <;> rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.index1604
#print axioms Erdos366.Skeleton.Neutral.left1604
#print axioms Erdos366.Skeleton.Neutral.right1604
#print axioms Erdos366.Skeleton.Neutral.apart1604
#print axioms Erdos366.Skeleton.Neutral.silent1604
#print axioms Erdos366.Skeleton.Neutral.silentMark1604
#print axioms Erdos366.Skeleton.Neutral.silentRow1604
