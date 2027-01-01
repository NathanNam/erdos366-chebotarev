import AH21Volume
import AA19Linear

namespace Erdos366.HeadBlock
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open scoped Classical
open Erdos366.Layer Erdos366.Flag Erdos366.BlockFlag Erdos366.Split
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Erdos366.GraphLift Erdos366.Cells Erdos366.Bands
open MeasureTheory Set
variable {p : Nat.Primes} {E β γ : Type} [Field E] {m k : ℕ}
  {A : Family p β} (g : β → Fontaine.Branch p E) (q : β → ℕ)
  (pos : β → Fin m) (D : Fin m → Fin k → 𝓞 E)
  (i : Cell A false γ) (C : Table A q γ E k) (Y : Table A q γ E m)

variable [Fintype β] [Fintype γ] (color : ℝ → γ)

/-- This coefficient uses the original active orders, including all
multiplicities on each frequency. It does not involve a choice of rows. -/
def originalMass (A : Family p β) (q : β → ℕ) :=
  ∫ x in Ioi 0, Cells.mass A q x / x

omit [Fintype γ] in
theorem live_sum :
    orderSum (countAt q i) = ∑ z : i.val, (q z.val.2 : ℝ) := by
  exact positive_sum (entries A false q i) (fun z => (q z.val.2:ℝ))
    (fun _ hz => Nat.cast_eq_zero.mpr hz)

theorem active_mass (hc : ∀ y, MeasurableSet {u | color u = y}) :
    originalMass A q = ∑ i : Cell A false γ,
      orderSum (countAt q i) * ∫ u in piece color i, (1:ℝ) / u := by
  simp only [originalMass,linear_mass A false color hc,live_sum]

end
end Erdos366.HeadBlock
