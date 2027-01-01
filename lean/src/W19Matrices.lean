import W19Taps
import W19Rows

namespace Erdos366.FrameCost
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage

open Erdos366.Flag
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
    {ι : Type} {m : ℕ} (τ : ι → Layer.Slot p E) (q : ι → ℕ)
    (P : ℕ) (a : ι → Fin m → (prism p).R E) (F : Coordinates p E m)
    (u : Fin m → Tilt p) (x : Tilt p) (L : ℕ)

def tapMatrix := flatten (integral p E m) (integral p E m) (inputMap F u)

def testMatrix (i : ι) := flatten (integral p E m) (integral p E 1) (singleRow P a i)

def idealMatrix [IsGalois ℚ E] (i : ι) := flatten (integral p E 1) (integral p E 1)
  ((parameter τ i ^ q i) • (LinearMap.id :
    Col ((prism p).R E) 1 →ₗ[((prism p).R E)] Col ((prism p).R E) 1))

end
end Erdos366.FrameCost
