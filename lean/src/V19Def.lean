import P18Source

namespace Erdos366.Flag
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep Erdos366.Layer
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {ι : Type} {m : ℕ} [IsGalois ℚ E] (τ : ι → Layer.Slot p E) (q : ι → ℕ)

def factorImage {S M N : Type} [CommRing S] [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] (L : M →ₗ[S] N) (P : ℕ) (z : S) :=
  LinearMap.range ((P:S) • L) ⊔ LinearMap.range (z • (LinearMap.id : N →ₗ[S] N))

abbrev factorQuot {S M N : Type} [CommRing S] [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] (L : M →ₗ[S] N) (P : ℕ) (z : S) :=
  N ⧸ factorImage L P z

variable (P : ℕ) (a : ι → Fin m → (prism p).R E)
    (F : Coordinates p E m) (u : Fin m → Tilt p) (x : Tilt p)

/-- Length before the integration in 7952. The image includes a copy of
the entire target multiplied by the cutoff, with no independence condition. -/
def finiteCost :=
  RLength (prism p) (algebraMap (prism p).A ((prism p).R E))
    (factorQuot (requests (parameter τ) (corrected a F u) q) P
      (cutoff p ((prism p).R E) x)) * Real.log p.val

end
end Erdos366.Flag
