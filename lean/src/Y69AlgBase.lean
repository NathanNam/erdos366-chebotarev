import U68Master

namespace Erdos366.Cyclic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Global366 Global366.SymStep Global366.Jet
open Global366.Jet.L62 Global366.Jet.L63 OAI.NumberTheory.Beal.Jets

open Erdos366.Jets

/-- A series for the scalar cokernel on the test-field tensor.
All lengths are taken over the coefficient ring A. -/
def ScalarSeries {p : Nat.Primes} {E : Type} [Field E] (z : Tilt p)
    (L : ℕ) (a : (prism p).R E) (r : ℝ) : Prop :=
  let S := (prism p).R E
  let J := floorIdeal E z L ⊔ Ideal.span ({a} : Set S)
  let _ := Module.compHom (S ⧸ J) (algebraMap (prism p).A S)
  NaturalSeries p (nu p z) (S ⧸ J) r

end
end Erdos366.Cyclic
