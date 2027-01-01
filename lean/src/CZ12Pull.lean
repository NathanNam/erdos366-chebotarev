import CW11Choose

namespace Erdos366.RunFactors
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
open scoped Classical
open NumberField OAI.NumberTheory.Transcendence.Arith
open Erdos366.SplitDigits Erdos366.DigitPrice Erdos366.BatchGate Erdos366.DigitLifts
variable {E : Type} [Field E] [NumberField E] {p : ℕ}

/-- An automorphism acts on the ring of integers and its nonzero elements. -/
def onInts (τ : Gal(E/ℚ)) : 𝓞 E ≃+* 𝓞 E :=
  RingOfIntegers.mapRingEquiv τ.toRingEquiv

def rotate (m : Multiplier E) (τ : Gal(E/ℚ)) : Multiplier E :=
  ⟨onInts τ m.value, (map_ne_zero_iff (onInts τ) (onInts τ).injective).mpr m.ne⟩

theorem coe_rotate (m : Multiplier E) (τ : Gal(E/ℚ)) :
    ((rotate m τ).value : E) = τ (m.value : E) := rfl

/-- The inner g and g⁻¹ cancel on the order, before passage to any quotient. -/
theorem pull_identity (g τ : Gal(E/ℚ)) (x : 𝓞 E) :
    RingOfIntegers.mapRingHom (g * τ⁻¹ * g⁻¹).toRingHom
        (RingOfIntegers.mapRingHom g.toRingHom x) =
      RingOfIntegers.mapRingHom g.toRingHom ((onInts τ).symm x) := by
  apply RingOfIntegers.ext
  change g (τ.symm (g.symm (g (x : E)))) = g (τ.symm (x : E))
  rw [g.symm_apply_apply]

end
end Erdos366.RunFactors
