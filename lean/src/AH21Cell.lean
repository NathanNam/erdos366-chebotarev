import AH21Joint

namespace Erdos366.GraphLift
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open scoped Classical
open Erdos366.Flag
open Erdos366.Layer Erdos366.BlockFlag Erdos366.Cells Erdos366.Primary
open Global366 OAI.NumberTheory.Beal.Jets NumberField
open Set MeasureTheory
variable {p : Nat.Primes} {E β γ : Type} [Field E] {m k r : ℕ}
  {A : Family p β} (g : β → Fontaine.Branch p E) (q : β → ℕ)
  (pos : β → Fin m) (D : Fin m → Fin k → 𝓞 E)
  (i : Cell A false γ)

abbrev Live (q : β → ℕ) (i : Cell A false γ) :=
  {z : i.val // 0 < entries A false q i z}

abbrev Table (A : Family p β) (q : β → ℕ) (γ E : Type) (k : ℕ) :=
  ∀ i : Cell A false γ, Live q i → Fin k → E

def location (z : Live q i) := slot A false g i z.val
def countAt (z : Live q i) := entries A false q i z.val

def earlier (E : Type) [Field E] (z : Live q i) : Fin m → E :=
  Pi.single (pos z.val.val.2) 1

def outer (z : Live q i) (j : Fin k) : E := D (pos z.val.val.2) j

def Valid (C : Table A q γ E k) : Prop :=
  ∀ i, filtered (location g q i) (countAt q i) (outer q pos D i) (C i)

def Paired (C : Table A q γ E k) (Z : Table A q γ E m) : Prop :=
  ∀ i, synchronized (location g q i) (earlier q pos i E) (outer q pos D i) (C i) (Z i)

variable (C : Table A q γ E k)

theorem table_exists (h : Valid g q pos D C) :
    ∃! Z, Paired g q pos D C Z := by
  have aux (a : Cell A false γ) := synchronize (location g q a) (countAt q a)
    (earlier q pos a E) (outer q pos D a) (C a) (h a)
  choose Z hZ using fun a => (aux a).exists
  exact ⟨Z,hZ,fun W hW => funext fun a => (aux a).unique (hW a) (hZ a)⟩

end
end Erdos366.GraphLift
