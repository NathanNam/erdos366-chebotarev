import AI21Axes
import R18Blocks

namespace Erdos366.TwoBlocks
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open scoped Classical
open Erdos366.Layer Erdos366.Flag Erdos366.BlockFlag Erdos366.Split
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Erdos366.HeadBlock
variable {p : Nat.Primes} {E ι : Type} [Field E] {m n : ℕ}
  (τ : ι → Layer.Slot p E) (q : ι → ℕ)
  (r : ι → Bool) (c : ι → Fin (m+n) → E)

abbrev Side (r : ι → Bool) (b : Bool) := {i // r i = b}

def pick (r : ι → Bool) : Side r false ⊕ Side r true ≃ ι :=
  Equiv.ofBijective (Sum.elim Subtype.val Subtype.val) (by
    constructor
    · rintro (⟨i,hi⟩|⟨i,hi⟩) (⟨j,hj⟩|⟨j,hj⟩) h <;>
        change i = j at h <;> subst j <;> first | rfl | cases (hi.symm.trans hj)
    · intro i
      cases hr : r i with
      | false => exact ⟨.inl ⟨i,hr⟩,rfl⟩
      | true => exact ⟨.inr ⟨i,hr⟩,rfl⟩)

def front (i : Side r false) := upper (c i.val)
def prior (i : Side r true) := upper (c i.val)
def back (i : Side r true) := Erdos366.Split.lower (c i.val)

def Ordered : Prop :=
  (∀ i : Side r false, Erdos366.Split.lower (c i.val) = 0) ∧
    Independent (τ ∘ Subtype.val) (front r c) ∧
    Independent (τ ∘ Subtype.val) (back r c)

theorem picked_rows (h : Ordered τ r c) :
    c ∘ pick r = triangle (front r c) (prior r c) (back r c) := by
  funext i
  cases i with
  | inl a =>
    change c a.val = Fin.append (upper (c a.val)) (0 : Fin n → E)
    rw [← h.1 a,halves]
  | inr a => exact (halves (c a.val)).symm

theorem picked_index {T : Type} (f : ι → T) :
    f ∘ pick r = Sum.elim (f ∘ Subtype.val) (f ∘ Subtype.val) := by
  funext i
  cases i <;> rfl

end
end Erdos366.TwoBlocks
