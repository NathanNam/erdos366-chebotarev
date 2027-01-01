import PulseFunctional
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.NumberTheory.MulChar.Lemmas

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

theorem L_right (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    conj (LFunction χ (conj s)) = LFunction χ⁻¹ s := by
  rw [LFunction_eq_LSeries χ (by rwa [conj_re]), LFunction_eq_LSeries _ hs,
    LSeries, LSeries, Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀,
    ← Complex.conj_cpow (n:ℂ) s (by simp [Real.pi_ne_zero.symm]), map_natCast (conj : ℂ →+* ℂ)]
  exact congrArg (· / (n:ℂ)^s) (MulChar.star_apply' χ n)

theorem L_conjugate (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s ≠ 1) :
    conj (LFunction χ (conj s)) = LFunction χ⁻¹ s := by
  have hp : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) _).isPreconnected
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
    (f := conj ∘ LFunction χ ∘ conj) (g := LFunction χ⁻¹)
    ?_ ?_ hp (by simp : (2:ℂ) ∈ ({1}ᶜ : Set ℂ)) ?_ hs
  · refine DifferentiableOn.analyticOnNhd (fun t ht => ?_) isOpen_compl_singleton
    apply DifferentiableAt.differentiableWithinAt
    rw [differentiableAt_conj_conj_iff]
    exact differentiableAt_LFunction _ _ (.inl (by intro e; apply (show t ≠ 1 from ht); simpa using congrArg (conj : ℂ →+* ℂ) e))
  · exact DifferentiableOn.analyticOnNhd (fun t ht =>
      (differentiableAt_LFunction _ _ (.inl ht)).differentiableWithinAt) isOpen_compl_singleton
  · exact eventually_of_mem
      ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simp : 1 < (2:ℂ).re))
      (fun _ ht => L_right χ ht)

theorem logDeriv_L_conj (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s ≠ 1) :
    logDeriv (LFunction χ⁻¹) s = conj (logDeriv (LFunction χ) (conj s)) := by
  have he : LFunction χ⁻¹ =ᶠ[𝓝 s] conj ∘ LFunction χ ∘ conj :=
    (eventually_ne_nhds hs).mono fun _ h => (L_conjugate χ h).symm
  have hd := (differentiableAt_LFunction χ (conj s) (.inl (by intro e; apply hs; simpa using congrArg (conj : ℂ →+* ℂ) e))).hasDerivAt.conj_conj
  rw [conj_conj] at hd
  rw [logDeriv_apply, he.deriv_eq, hd.deriv, ← L_conjugate χ hs, logDeriv_apply, map_div₀]

end Reflection
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Reflection.L_right
#print axioms Reflection.L_conjugate
#print axioms Reflection.logDeriv_L_conj
