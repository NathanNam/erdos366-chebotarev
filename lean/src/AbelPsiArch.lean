import AbelPsiLift
import AbelTemper

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

theorem archLift_tempered (c : ℂ) {e : ℂ} (he : e=0 ∨ e=1) : tempered (archLift c e) := by
  have hn : ‖e‖ ≤ 1 := by rcases he with rfl|rfl <;> simp
  have h₁ : tempered (fun z : ℂ => Complex.digamma ((z+e)/2)) := by
    apply tempered_linear (C := 258)
    intro z hl _ _
    have ht : 1/4 ≤ ((z+e)/2).re := by
      rcases he with rfl|rfl <;> norm_num [Complex.div_ofNat_re] <;> linarith
    refine (psi_growth ht).trans ?_
    rw [norm_div,Complex.norm_two]
    linarith [norm_add_le z e,norm_nonneg z]
  have h₂ : tempered (fun z : ℂ => Complex.digamma ((3-z-e)/2)) := by
    apply tempered_linear (C := 387)
    intro z _ hu _
    have ht : 1/4 ≤ ((3-z-e)/2).re := by
      rcases he with rfl|rfl <;> norm_num [Complex.div_ofNat_re] <;> linarith
    refine (psi_growth ht).trans ?_
    rw [norm_div,Complex.norm_two]
    have h₃ := norm_sub_le (3:ℂ) z
    rw [Complex.norm_ofNat] at h₃
    linarith [norm_sub_le (3-z) e,norm_nonneg z]
  have h := ((tempered_id.sub (tempered_const 1)).mul
    ((tempered_const c).add ((h₁.add h₂).mul (tempered_const (2:ℂ)⁻¹)))).add
      (tempered_const (1-e))
  unfold archLift
  simp only [div_eq_mul_inv] at h ⊢
  exact h

theorem archLift_rewrite (c : ℂ) {e : ℂ} (he : e=0 ∨ e=1) {z : ℂ} (hz : z.re < 1) :
    archLift c e z = (z-1) * (c + (Complex.digamma ((z+e)/2) +
      Complex.digamma ((1-z+e)/2))/2) := by
  unfold archLift
  rcases he with rfl|rfl
  · have hp : 0 < ((1-z)/2).re := by
      rw [Complex.div_ofNat_re,Complex.sub_re,Complex.one_re]
      linarith
    have hn : (1-z)/2 ≠ 0 := by simpa using psi_no_poles hp 0
    have ht : (z-1) * ((1-z)/2)⁻¹ = -2 := (mul_inv_eq_iff_eq_mul₀ hn).mpr (by ring)
    rw [sub_zero,add_zero (1-z),show (3-z)/2 = (1-z)/2 + 1 by ring,
      Complex.digamma_apply_add_one _ (psi_no_poles hp)]
    linear_combination ht/2
  · rw [show (3-z-1)/2 = (1-z+1)/2 by ring,sub_self,add_zero]

open scoped ComplexConjugate

theorem archLift_center (c : ℂ) {e : ℂ} (he : e=0 ∨ e=1) (t : ℝ) :
    archLift c e (center t) = (center t-1) *
      (c + ((Complex.digamma ((center t+e)/2)).re:ℂ)) := by
  have hp : 0 < ((center t + e)/2).re := by
    rcases he with rfl|rfl <;> norm_num [center,Complex.div_ofNat_re]
  have hc : conj (center t) = 1-center t := by
    simp only [center,map_add,map_mul,map_div₀,map_one,map_ofNat,Complex.conj_ofReal,Complex.conj_I]
    ring
  have he' : conj e = e := by rcases he with rfl|rfl <;> simp
  have h : (1-center t+e)/2 = conj ((center t+e)/2) := by
    rw [map_div₀,map_add,hc,he',map_ofNat]
  rw [archLift_rewrite c he (by norm_num [center]),h,psi_conj hp,Complex.add_conj,
    Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms archLift_tempered
#print axioms archLift_rewrite
#print axioms archLift_center
