import PulseGamma
import PulseConj
import PulseZeros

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
theorem gamma_log_conj (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) :
    logDeriv (gammaFactor χ⁻¹) s = conj (logDeriv (gammaFactor χ) (conj s)) := by
  have hd := (gamma_diff χ (s := conj s) hs).hasDerivAt.conj_conj
  rw [conj_conj] at hd
  rw [logDeriv_apply, gamma_conj, hd.deriv, logDeriv_apply, map_div₀]
  rfl

def center (t : ℝ) := (1:ℂ)/2 + (t:ℂ)*I

def archSymbol (χ : DirichletCharacter ℂ q) (t : ℝ) :=
  (Complex.log q).re/2 + (logDeriv (gammaFactor χ) (center t)).re

def primeSymbol (χ : DirichletCharacter ℂ q) (t : ℝ) :=
  (logDeriv (LFunction χ) (center t)).re

theorem critical_cancel (hχ : χ.IsPrimitive) (t : ℝ)
    (hne : LFunction χ (center t) ≠ 0) :
    archSymbol χ t + primeSymbol χ t = 0 := by
  let z := center t
  have h0 : 0 < z.re := by norm_num [z,center]
  have h1 : z ≠ 1 := by
    intro h
    have e := congrArg Complex.re h
    norm_num [z,center] at e
  have hz : z ≠ 0 := by intro h; simp [h] at h0
  have h0' : 0 < (conj z).re := h0
  have h1' : conj z ≠ 1 := by intro h; apply h1; simpa using congrArg (conj : ℂ →+* ℂ) h
  have hz' : conj z ≠ 0 := by intro h; apply hz; simpa using congrArg (conj : ℂ →+* ℂ) h

  have he : 1 - conj z = z := by
    apply Complex.ext <;> norm_num [z,center]
  have hn : completedLFunction χ z ≠ 0 := by
    intro h
    apply hne
    change LFunction χ z = 0
    rw [LFunction_eq_completed_div_gammaFactor _ _ (.inl hz), h, zero_div]
  have hd : completedLFunction χ (1 - conj z) ≠ 0 := he.symm ▸ hn
  have hi := hd
  rw [hχ.completedLFunction_one_sub] at hi
  have hh := completed_cancel hχ hz' h1' hd
  rw [he, completed_expand χ h0 h1 hn,
    completed_expand χ⁻¹ h0' h1' (right_ne_zero_of_mul hi),
    logDeriv_L_conj χ h1', gamma_log_conj χ h0', conj_conj] at hh
  have h := congrArg Complex.re hh
  simp only [add_re, conj_re, zero_re] at h
  unfold archSymbol primeSymbol
  linear_combination h / 2

theorem ae_cancel (hχ : χ.IsPrimitive) :
    ∀ᵐ t : ℝ, archSymbol χ t = - primeSymbol χ t := by
  filter_upwards [L_ae χ] with t ht
  exact eq_neg_of_add_eq_zero_left (critical_cancel hχ t ht)

theorem integral_cancel (hχ : χ.IsPrimitive) (w : ℝ → ℝ) :
    (∫ t, archSymbol χ t * w t) + (∫ t, primeSymbol χ t * w t) = 0 := by
  have he : (fun t => archSymbol χ t * w t) =ᵐ[volume] fun t => -(primeSymbol χ t * w t) := by
    filter_upwards [ae_cancel hχ] with t ht
    rw [ht, neg_mul]
  rw [integral_congr_ae he,integral_neg,neg_add_cancel]

end Reflection
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Reflection.gamma_log_conj
#print axioms Reflection.critical_cancel
#print axioms Reflection.ae_cancel
#print axioms Reflection.integral_cancel
