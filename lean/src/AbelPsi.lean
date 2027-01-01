import AbelPsiArch
import PlanPsi

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

/-- The factor z−1 removes the possible reflected digamma pole at 1.
On the central line the two digamma values are conjugate. -/
theorem arch_extension_value {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) :
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    ∃ A : ℂ → ℂ, DifferentiableOn ℂ A strip ∧ tempered A ∧
      A 1 = (1+((χ (-1)).re:ℂ))/2 ∧
      ∀ t : ℝ, A (center t) = (center t - 1) * (2 * (archSymbol χ.primitiveCharacter t:ℂ)) := by
  obtain ⟨e,he,hp⟩ := psi_primitive_shift χ
  have hs : e = 0 ∨ e = 1 := hp.imp And.left And.left
  let c := (Real.log χ.conductor:ℂ) - Real.log Real.pi
  refine ⟨archLift c e, archLift_diff c hs,archLift_tempered c hs,?_,?_⟩
  · rcases hp with ⟨rfl,h⟩|⟨rfl,h⟩ <;> norm_num [archLift,h]
  intro t
  have hz : 0 < (center t + e).re := by rcases hs with rfl|rfl <;> norm_num [center]
  rw [archLift_center c hs,psi_symbol _ χ.primitiveCharacter t e he hz]
  unfold c
  push_cast
  ring

theorem arch_extension {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) :
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    ∃ A : ℂ → ℂ, DifferentiableOn ℂ A strip ∧ tempered A ∧
      ∀ t : ℝ, A (center t) = (center t - 1) * (2 * (archSymbol χ.primitiveCharacter t:ℂ)) := by
  obtain ⟨A,ha,hb,_,hc⟩ := arch_extension_value χ
  exact ⟨A,ha,hb,hc⟩

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms arch_extension_value
#print axioms arch_extension
