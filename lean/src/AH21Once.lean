import AH21Patch
import R18Signed

namespace Erdos366.GraphLift
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open scoped Classical
open Erdos366.Flag
open Erdos366.Layer
variable {p : Nat.Primes} {E ι : Type} [Field E] {n : ℕ}
  (τ : ι → Layer.Slot p E) (q : ι → ℕ)
  (b c : ι → Fin n → E)
variable [Fintype ι]

def filtered : Prop :=
  ∀ t, Moves E (localQ τ t q) (rowsAt τ t b) (rowsAt τ t c)

def factorAt (t : Layer.Slot p E) :=
  multDet E (localQ τ t q) (rowsAt τ t b) (rowsAt τ t c)

theorem factor_ne (h : filtered τ q b c) (t : Layer.Slot p E) :
    factorAt τ q b c t ≠ 0 := multDet_ne _ _ _ (h t)

variable [NumberField E] [IsGalois ℚ E]
  (F : Coordinates p E n) (d : Fin n → ℝ)

/-- At a fixed indexing one can pass directly from the aligned change to
real shifts. No positivity assumption on the orders enters this step. -/
theorem one_slot (t : Layer.Slot p E) (hb : Independent τ b)
    (ho : off τ t b c) (h : Moves E (localQ τ t q) (rowsAt τ t b) (rowsAt τ t c)) :
    signedCost τ q F c d = signedCost τ q F b d + increment t (factorAt τ q b c t) := by
  have a (u : Fin n → Tap p) : rawCost τ q F c u =
      rawCost τ q F b u + increment t (factorAt τ q b c t) :=
    aligned_change τ t q F (fun j => (u j).val) (fun j => (u j).property) b c hb ho h
  exact (tap_laws τ q F b hb).constant _ _ a d

end
end Erdos366.GraphLift
