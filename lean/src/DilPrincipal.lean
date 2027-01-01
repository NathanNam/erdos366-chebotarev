import DilZetaWeight

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

open DirichletCharacter

theorem principal_log {M : ℕ} [NeZero M] :
    letI : NeZero (1 : DirichletCharacter ℂ M).conductor :=
      ⟨(1 : DirichletCharacter ℂ M).conductor_ne_zero⟩;
    DirichletCharacter.LFunction (1 : DirichletCharacter ℂ M).primitiveCharacter =
      riemannZeta := by
  have h {N : ℕ} [NeZero N] (hn : N = 1) (χ : DirichletCharacter ℂ N) :
      DirichletCharacter.LFunction χ = riemannZeta := by
    subst N
    exact LFunction_modOne_eq
  let : NeZero (1 : DirichletCharacter ℂ M).conductor :=
    ⟨(1 : DirichletCharacter ℂ M).conductor_ne_zero⟩
  exact h conductor_one (1 : DirichletCharacter ℂ M).primitiveCharacter

theorem principal_log_factor {M : ℕ} [NeZero M] {s : ℂ} (hs : s ≠ 1) :
    letI : NeZero (1 : DirichletCharacter ℂ M).conductor :=
      ⟨(1 : DirichletCharacter ℂ M).conductor_ne_zero⟩;
    -(logDeriv (DirichletCharacter.LFunction
      (1 : DirichletCharacter ℂ M).primitiveCharacter) s) = zetaFactor s / (s-1) := by
  rw [principal_log (M := M),zetaFactor_off hs,mul_div_cancel_left₀ _ (sub_ne_zero.mpr hs)]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms principal_log
#print axioms principal_log_factor
