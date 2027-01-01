import AH21Cell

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
variable (π : Layout m k r) (C : Table A q γ E k) (Z : Table A q γ E m)

def graphRows (π : Layout m k r) (pos : β → Fin m) (D : Fin m → Fin k → 𝓞 E) (j : β) :=
  lifted (left π) (fun i => BlockFlag.pad π (D i)) (pos j)

theorem original_row (l : β) :
    (fun j => (graphRows π pos D l j : E)) =
      BlockFlag.join π (Pi.single (pos l) (1:E)) (fun j => (D (pos l) j : E)) := by
  funext a
  rcases cover_axes π a with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · rw [join_left]
    simp [graphRows,lifted,Primary.axis,BlockFlag.pad,join_left,Pi.single_apply,
      (left_inj π).eq_iff]
  · rw [join_right]
    simp [graphRows,lifted,Primary.axis,BlockFlag.pad,join_right,
      Ne.symm (crossed π (pos l) j)]

theorem live_rows :
    (fun z : Live q i => fun j => (entries A false (graphRows π pos D) i z.val j : E)) =
      together π (earlier q pos i E) (outer q pos D i) := by
  funext z
  exact original_row pos D π z.val.val.2

end
end Erdos366.GraphLift
