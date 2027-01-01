import BO78Residue
import BO78Global

namespace Erdos366.RingGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
open IsLocalRing Erdos366.AgreeGate

/-- One global element, mapping to a uniformizer at every chosen place.
No field, quotient digit or map on polynomial extensions is supplied. -/
structure Sites (O : Type) [CommRing O] (V : Type) (b : ℕ) where
  pos : 0 < b
  delta : O
  R : V → Type
  [rings : ∀ v, CommRing (R v)]
  [domains : ∀ v, IsDomain (R v)]
  [dvrs : ∀ v, IsDiscreteValuationRing (R v)]
  σ : ∀ v, O →+* R v
  unitStep : ∀ v, Irreducible (σ v delta)
  finite : ∀ v, Finite (ResidueField (R v))

attribute [instance] Sites.rings Sites.domains Sites.dvrs

variable {O V : Type} [CommRing O] {b : ℕ} (A : Sites O V b)

abbrev fields (v : V) := ResidueField (A.R v)

instance cardField (v : V) : Fintype (fields A v) := @Fintype.ofFinite _ (A.finite v)

def localData (v : V) : PlaceData (fields A v) := place A.pos (A.unitStep v)

abbrev localRingAt (v : V) := Extension b (A.σ v A.delta)
abbrev globalRing := Extension b A.delta

def atPlace (v : V) : globalRing A →+* localRingAt A v :=
  extend b A.delta (A.σ v)

def reduction (n : V → ℕ) : globalRing A →+* Batch (localData A) n :=
  RingHom.pi fun v => (reduceAt (localData A v) (n v)).comp (atPlace A v)

theorem reduction_at (n : V → ℕ) (x : globalRing A) (v : V) :
    reduction A n x v = reduceAt (localData A v) (n v) (atPlace A v x) := rfl

theorem at_root (v : V) :
    atPlace A v (root b A.delta) = (localData A v).t :=
  extend_root b A.delta (A.σ v)

theorem at_vector (v : V) (x : Fin b → O) :
    atPlace A v (vector b A.delta x) =
      vector b (A.σ v A.delta) (A.σ v ∘ x) :=
  extend_vector b A.delta (A.σ v) x

end
end Erdos366.RingGate
