import PulseFunctional
import Mathlib.Analysis.Calculus.Deriv.Star

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open NumberField GainLink.Packet GainLink Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {M : ℕ}

namespace Reflection
variable (T : Slots K M) {D : Mesh} {x y : Prof K}

open Complex DirichletCharacter Filter
open scoped ComplexConjugate Topology
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

omit [NeZero q] in
theorem gamma_ne (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) :
    gammaFactor χ s ≠ 0 := by
  unfold gammaFactor
  split
  · exact Gammaℝ_ne_zero_of_re_pos hs
  · exact Gammaℝ_ne_zero_of_re_pos (by simp; linarith)

omit [NeZero q] in
theorem gamma_diff (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (gammaFactor χ) s := by
  have h : DifferentiableAt ℂ (fun z => (gammaFactor χ z)⁻¹) s := by
    by_cases he : χ.Even
    · simp only [he.gammaFactor_def]
      exact differentiable_Gammaℝ_inv _
    · simp only [gammaFactor, ite_eq_right he]
      have ht := (differentiable_Gammaℝ_inv (s + 1)).comp s (by fun_prop : DifferentiableAt ℂ (fun z => z+1) s)
      exact ht
  have ht := h.inv (inv_ne_zero (gamma_ne χ hs))
  change DifferentiableAt ℂ ((gammaFactor χ)⁻¹)⁻¹ s at ht
  rwa [inv_inv] at ht

omit [NeZero q] in
theorem gamma_conj (χ : DirichletCharacter ℂ q) :
    gammaFactor χ⁻¹ = conj ∘ gammaFactor χ ∘ conj := by
  have h (z : ℂ) : conj (Gammaℝ (conj z)) = Gammaℝ z := by
    have hp : (Real.pi:ℂ).arg ≠ Real.pi := by
      simp [Complex.arg_ofReal_of_nonneg Real.pi_pos.le, Real.pi_ne_zero.symm]
    have e := Complex.conj_cpow (Real.pi:ℂ) (-z/2) hp
    have f := Complex.Gamma_conj (z/2)
    simp only [map_div₀, map_ofNat, map_neg, conj_ofReal] at e f
    simp only [Gammaℝ_def, map_mul, ← e, f, conj_conj]
  funext z
  have he : χ⁻¹.Even ↔ χ.Even := by
    simp [DirichletCharacter.Even, MulChar.inv_apply_eq_inv']
  simp only [Function.comp_apply, gammaFactor, he]
  split
  · exact (h _).symm
  · simpa using (h (z+1)).symm

theorem completed_expand (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1)
    (hn : completedLFunction χ s ≠ 0) :
    logDeriv (completedLFunction χ) s =
      logDeriv (LFunction χ) s + logDeriv (gammaFactor χ) s := by
  have he : LFunction χ =ᶠ[𝓝 s] fun z => completedLFunction χ z / gammaFactor χ z :=
    (eventually_ne_nhds (show s ≠ 0 by intro h; simp [h] at hs)).mono fun z hz =>
      LFunction_eq_completed_div_gammaFactor χ z (.inl hz)
  have hd := differentiableAt_completedLFunction χ s
    (.inl (by intro h; simp [h] at hs)) (.inl h1)
  rw [(logDeriv_congr_nhds he).eq_of_nhds,
    logDeriv_fun_div (f := completedLFunction χ) (g := gammaFactor χ)
      s hn (gamma_ne χ hs) hd (gamma_diff χ hs), sub_add_cancel]

end Reflection
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Reflection.gamma_ne
#print axioms Reflection.gamma_diff
#print axioms Reflection.gamma_conj
#print axioms Reflection.completed_expand
