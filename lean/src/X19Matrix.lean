import W19Pull

namespace Erdos366.Diagonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage
open Erdos366.FrameCost

/-- Each tap is a base-ring scalar. Expansion against the integral basis
repeats that scalar on the entire block with the same column index. -/
theorem tap_diagonal (E : Type) [Field E] [NumberField E] {p : Nat.Primes} {m : ℕ}
    (t : Fin m → Tilt p) :
    tapMatrix (LinearEquiv.refl _ _ : Coordinates p E m) t =
      Matrix.diagonal (fun i : Fin m × Over.Ix E => bracket p (t i.1)) := by
  apply Matrix.ext_of_mulVec_single
  intro k
  generalize (Pi.single k 1 : Fin m × Over.Ix E → (prism p).A) = w
  obtain ⟨v,rfl⟩ := (integral p E m).surjective w
  funext ⟨j,r⟩
  rw [tapMatrix,flatten_apply,Matrix.mulVec_diagonal,integral_apply,integral_apply]
  exact Over.proj_l_mul (K := E) r (bracket p (t j)) (v j)

end
end Erdos366.Diagonal
