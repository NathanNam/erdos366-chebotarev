import CZ12Orbit
import CZ12Pull

namespace Erdos366.RunFactors
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
open scoped Classical
open NumberField OAI.NumberTheory.Transcendence.Arith
open Erdos366.SplitDigits Erdos366.DigitPrice Erdos366.BatchGate Erdos366.DigitLifts
variable {E : Type} [Field E] [NumberField E] {p : ℕ}

/-- Membership transport is proved on actual ideals, with the inverse
in the position and the forward action on the chosen generator. -/
theorem transport {v : PPlace E p} {g : Gal(E/ℚ)} {m : Multiplier E}
    (gen : Generates v {g} m) (τ : Gal(E/ℚ)) :
    Generates (position v g τ) {g} (rotate m τ) := by
  simp only [Generates, Finset.prod_singleton] at gen ⊢
  ext x
  rw [Ideal.mem_span_singleton]
  change (onInts τ m.value ∣ x) ↔
    RingOfIntegers.mapRingHom (g * τ⁻¹ * g⁻¹).toRingHom
      (RingOfIntegers.mapRingHom g.toRingHom x) ∈ v.val.asIdeal
  rw [pull_identity]
  change _ ↔ (onInts τ).symm x ∈ primeAt v g
  rw [← gen, Ideal.mem_span_singleton]
  constructor
  · intro h
    simpa only [RingEquiv.symm_apply_apply] using map_dvd (onInts τ).symm h
  · intro h
    simpa only [RingEquiv.apply_symm_apply] using map_dvd (onInts τ) h

/-- Principality of one factor suffices for the run. -/
theorem initial (v : PPlace E p) (g : Gal(E/ℚ))
    (principal : (primeAt v g).IsPrincipal) :
    ∃ m : Multiplier E, Generates v {g} m := by
  obtain ⟨a,ha⟩ := principal.principal
  have nz : a ≠ 0 := by
    intro hz
    have he : primeAt v g = ⊥ := by simp [ha,hz]
    exact (v.val.comap g.toRingHom).ne_bot he
  refine ⟨⟨a,nz⟩,?_⟩
  simpa only [Generates,Finset.prod_singleton] using ha.symm

end
end Erdos366.RunFactors
