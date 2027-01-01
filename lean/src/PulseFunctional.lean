import PulseSplit
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open NumberField GainLink.Packet GainLink Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {M : ℕ}

namespace Reflection
variable (T : Slots K M) {D : Mesh} {x y : Prof K}

open Complex DirichletCharacter
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- Mathlib's completion omits the conductor, so the derivative picks up log q. -/
theorem completed_cancel (hχ : χ.IsPrimitive) {s : ℂ} (h₀ : s ≠ 0) (h₁ : s ≠ 1)
    (hne : completedLFunction χ (1-s) ≠ 0) :
    logDeriv (completedLFunction χ) (1-s) +
      logDeriv (completedLFunction χ⁻¹) s + Complex.log q = 0 := by
  have eq : completedLFunction χ ∘ (fun z : ℂ => 1-z) =
      fun z : ℂ => (q:ℂ) ^ (z - 1/2) * rootNumber χ * completedLFunction χ⁻¹ z :=
    funext hχ.completedLFunction_one_sub
  rw [hχ.completedLFunction_one_sub] at hne
  have hp := left_ne_zero_of_mul hne
  have hn := right_ne_zero_of_mul hne
  have hr := right_ne_zero_of_mul hp
  have hq : (q:ℂ) ≠ 0 := NeZero.ne _
  have he : DifferentiableAt ℂ (fun z : ℂ => z - 1/2) s := by fun_prop
  have hc : DifferentiableAt ℂ (fun z : ℂ => (q:ℂ) ^ (z - 1/2)) s :=
    he.const_cpow (.inl hq)
  have hd := differentiableAt_completedLFunction χ (1-s) (.inl (sub_ne_zero.mpr h₁.symm))
    (.inl (by intro h; apply h₀; linear_combination -h))
  have hi := differentiableAt_completedLFunction χ⁻¹ s (.inl h₀) (.inl h₁)
  have der := congrArg (fun f : ℂ → ℂ => logDeriv f s) eq
  rw [logDeriv_comp hd (by fun_prop), logDeriv_fun_mul (f := fun z : ℂ => (q:ℂ) ^ (z - 1/2) * rootNumber χ) (g := completedLFunction χ⁻¹) s hp hn (hc.mul_const _) hi,
    logDeriv_mul_const (f := fun z : ℂ => (q:ℂ) ^ (z - 1/2)) s _ hr, logDeriv_fun_comp (g := fun z : ℂ => z - 1/2) (f := fun z : ℂ => (q:ℂ)^z)
    (by fun_prop (disch := exact Or.inl hq)) he, Complex.logDeriv_const_cpow hq] at der
  simp at der
  linear_combination -der

end Reflection
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Reflection.completed_cancel
