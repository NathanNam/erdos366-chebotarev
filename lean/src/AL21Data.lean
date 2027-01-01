import AL21Single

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

/-- An independently indexed list. Entries are (positive order, block, row).
The index is the position in this list, before any choice of an old label. -/
abbrev Batch (E : Type) (m : ℕ) := List (ℕ × ℕ × (Fin m → E))
abbrev Idx (B : Batch E m) := Fin B.length

def orders (B : Batch E m) (i : Idx B) := (B.get i).1
def labels (B : Batch E m) (i : Idx B) := (B.get i).2.1
def coeffs (B : Batch E m) (i : Idx B) := (B.get i).2.2

abbrev Data (p : Nat.Primes) (E : Type) [Field E] (m : ℕ) :=
  Fontaine.Branch p E → ℝ → Batch E m

variable {A : Family p β} (P : Plan k m) (g : β → Fontaine.Branch p E) (q : β → ℕ)
  (pos : β → Fin n) (D : Fin n → Fin m → 𝓞 E) (F : Data p E m)

def before (A : Family p β) (x : ℝ) (v : Fontaine.Branch p E)
    (j : Original A g q x v) (a : Fin m) : E := D (pos j.val) a

def oldOrder (A : Family p β) (x : ℝ) (v : Fontaine.Branch p E)
    (j : Original A g q x v) := q j.val

/-- Conditions on original frequencies only. Each positive order level
has the same span, with both lists independent at the given slot. -/
def Conditions (A : Family p β) : Prop :=
  ∀ v x, 0 < x →
    LinearIndependent E (before g q pos D A x v) ∧
    LinearIndependent E (coeffs (F v x)) ∧
    (∀ j, 0 < orders (F v x) j) ∧
    (∀ l : ℕ, 0 < l → level E (oldOrder g q A x v) l (before g q pos D A x v) =
      level E (orders (F v x)) l (coeffs (F v x))) ∧
    Within P (labels (F v x)) (coeffs (F v x))

def StepData (g : β → Fontaine.Branch p E) (F : Data p E m) : Prop :=
  ∀ j, (range (F (g j))).Finite ∧ ∀ y, MeasurableSet {x | F (g j) x = y}

def readList (F : Data p E m) (u : ℝ) (t : Layer.Slot p E) :=
  F t.2 ((p.val:ℝ)^t.1 * u)

end
end Erdos366.SourceLists

