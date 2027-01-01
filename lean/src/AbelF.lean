import AbelPulse
import AbelCenter

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open scoped ComplexConjugate
variable {M : ℕ}

theorem pulse_extension (hm : M.Prime) (hl : 2 < M) (χ : DirichletCharacter ℂ M)
    (d : Pulse M) :
    ∃ J : ℂ → ℂ, DifferentiableOn ℂ J strip ∧ tempered J ∧
      (∀ t : ℝ, J (center t) = (center t - 1) * conj (componentMellin χ (fullPulse d) t)) ∧
      (∀ z : ℂ, 1 < z.re → z.re < 3/2 → J z = (z-1)*reflected (pulseShift χ d) z) := by
  have h := pul_mean hm hl χ d
  obtain ⟨hd,ht⟩ := pole_good h
  refine ⟨_,hd,ht,?_,fun z => pulse_right_match hm hl χ d⟩
  intro t
  have hc : MellinConvergent (clipped (pulFunction χ d)) (-(center t)) := by
    rw [pul_clip]
    exact (pulse_regular hm hl χ d (s:=center t) (by norm_num [center])).1
  rw [pole_at h t hc,pul_clip,pulse_mellin]
  rfl

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms pulse_extension
