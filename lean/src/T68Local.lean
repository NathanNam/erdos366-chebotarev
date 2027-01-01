import T68LocalLift

namespace Erdos366.Tile
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

open Set Filter NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open OAI.NumberTheory.Transcendence.Arith WithZero
open scoped Topology

variable {E : Type} [Field E] [NumberField E] (w : FinPlace E)
local notation "A" => w.adicCompletionIntegers E
local notation "F" => w.adicCompletion E



/-- The canonical map identifies the global and completed quotients. -/
def localEquiv (u : A) (hu : Valued.v (algebraMap A F u) = exp (-1 : ℤ)) (j : ℕ) :=
  residueEquiv (w.asIdeal ^ j) (Ideal.span ({u^j} : Set A)) (algebraMap (𝓞 E) A)
    (map_local_pow w u hu j) (local_approx w u hu j)

/-- This equivalence commutes with reduction at every depth. -/
theorem localEquiv_mk (u : A) (hu : Valued.v (algebraMap A F u) = exp (-1 : ℤ)) (j : ℕ)
    (x : 𝓞 E) :
    localEquiv w u hu j (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk (Ideal.span ({u^j} : Set A)) (algebraMap (𝓞 E) A x) := rfl

end
end Erdos366.Tile
