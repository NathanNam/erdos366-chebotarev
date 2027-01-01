import AK21Cells
import AH21Reindex
import AH21Cover

namespace Erdos366.SourceLists
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3300000
open scoped Classical
open Erdos366.Layer Erdos366.Flag Erdos366.TwoBlocks Erdos366.ManyBlocks
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Erdos366.GraphLift Erdos366.Cells Erdos366.Bands
open Set MeasureTheory
variable {p : Nat.Primes} {E ι β γ : Type} [Field E] {k m n : ℕ}

/-- The ordered conditions within one source slot. No coordinates
outside this slot or aligned occurrence indices occur here. -/
def Within : {k m : ℕ} → Plan k m → {ι : Type} →
    (ι → ℕ) → (ι → Fin m → E) → Prop
  | _, _, .one _, _, r, c => (∀ i, r i = 0) ∧ LinearIndependent E c
  | _, _, .snoc (k := h) P _, _, r, c =>
    (∀ i : Side (testLast h r) false, Erdos366.Split.lower (c i.val) = 0) ∧
    LinearIndependent E (back (testLast h r) c) ∧
    Within P (r ∘ Subtype.val) (front (testLast h r) c)

variable (τ : ι → Layer.Slot p E) (r : ι → ℕ)
  (J : Layer.Slot p E → Type) (R : ∀ t, J t → ℕ)
  (f : ∀ t, Fibre τ t → J t)
  (hr : ∀ t z, r z.val = R t (f t z))


def slice (hr : ∀ t z, r z.val = R t (f t z)) (k : ℕ) (b : Bool) (t : Layer.Slot p E)
    (z : Fibre (τ ∘ Subtype.val : Side (testLast k r) b → _) t) :
    Side (testLast k (R t)) b :=
  ⟨f t ⟨z.val.val,z.property⟩, by
    have h := z.val.property
    change decide (r z.val.val = k) = b at h
    have he : r z.val.val = R t (f t ⟨z.val.val,z.property⟩) := hr t ⟨z.val.val,z.property⟩
    rw [he] at h
    exact h⟩

theorem slice_inj (hf : ∀ t, Function.Injective (f t)) (b : Bool) (t : Layer.Slot p E) :
    Function.Injective (slice τ r J R f hr k b t) := by
  intro i j h
  have he : (⟨i.val.val,i.property⟩ : Fibre τ t) = ⟨j.val.val,j.property⟩ := hf t (congrArg Subtype.val h)
  exact Subtype.ext (Subtype.ext (congrArg (fun z : Fibre τ t => z.val) he))

end
end Erdos366.SourceLists

