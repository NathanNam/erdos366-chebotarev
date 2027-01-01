import AbelBase
import PlanPsiExp

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

theorem psi_exp_negative (z : ℂ) (hz : z.re ≤ 0) :
    ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖ := by
  rcases le_total ‖z‖ 1 with hs|hs
  · exact Complex.norm_exp_sub_one_le hs
  apply (norm_sub_le _ _).trans
  rw [Complex.norm_exp,norm_one]
  linarith [Real.exp_le_one_iff.mpr hz]

theorem psi_exp_difference {z w : ℂ} {c : ℝ} (hz : z.re ≤ c) (hw : w.re ≤ c) :
    ‖Complex.exp z - Complex.exp w‖ ≤ Real.exp c * (2 * ‖z-w‖) := by
  have aux (a b : ℂ) (ha : a.re ≤ b.re) (hb : b.re ≤ c) :
      ‖Complex.exp a - Complex.exp b‖ ≤ Real.exp c * (2 * ‖a-b‖) := by
    have he : Complex.exp a - Complex.exp b = Complex.exp b * (Complex.exp (a-b)-1) := by
      rw [mul_sub,mul_one,← Complex.exp_add,add_sub_cancel]
    rw [he,norm_mul,Complex.norm_exp]
    exact mul_le_mul (Real.exp_le_exp.mpr hb)
      (psi_exp_negative _ (by rw [Complex.sub_re]; exact sub_nonpos.mpr ha))
      (norm_nonneg _) (Real.exp_pos _).le
  rcases le_total z.re w.re with h|h
  · exact aux _ _ h hw
  · rw [norm_sub_rev,norm_sub_rev z w]
    exact aux _ _ h hz

theorem psi_denom (u : ℝ) :
    u ≤ (1 - Real.exp (-u)) * (1 + u) := by
  have h : Real.exp (-u) * (1+u) ≤ 1 := by
    rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one,add_comm]
    exact Real.add_one_le_exp _
  linarith

theorem psi_pointwise {w : ℂ} (hw : 1/4 ≤ w.re) {u : ℝ} (hu : 0 < u) :
    ‖psiExp w u‖ ≤ 16 * ‖w-1‖ * Real.exp ((-1/8)*u) := by
  have h₁ : (-(u:ℂ)).re ≤ -u/4 := by simp only [Complex.neg_re,Complex.ofReal_re]; linarith
  have h₂ : (-w * u).re ≤ -u/4 := by
    rw [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    nlinarith
  have he : (-(u:ℂ))-(-w*u) = (w-1)*u := by ring
  have h := psi_exp_difference h₁ h₂
  rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg hu.le] at h
  have hd : 0 < 1-Real.exp (-u) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))
  have hden : 1 - Complex.exp (-(u:ℂ)) = ((1-Real.exp (-u):ℝ):ℂ) := by simp
  rw [psiExp,norm_div,hden,Complex.norm_real,Real.norm_of_nonneg hd.le,div_le_iff₀ hd]
  apply h.trans
  have h₃ : (1+u) * Real.exp (-u/4) ≤ 8 * Real.exp ((-1/8)*u) := by
    calc
      _ ≤ (8 * Real.exp (u/8)) * Real.exp (-u/4) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (u/8)]) (Real.exp_pos _).le
      _ = _ := by rw [mul_assoc,← Real.exp_add]; congr 2; ring
  calc
    _ = 2 * ‖w-1‖ * (u * Real.exp (-u/4)) := by ring
    _ ≤ 2 * ‖w-1‖ * ((1-Real.exp (-u)) * (1+u) * Real.exp (-u/4)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (psi_denom u)
        (Real.exp_pos _).le) (by positivity)
    _ ≤ 2 * ‖w-1‖ * ((1-Real.exp (-u)) * (8 * Real.exp ((-1/8)*u))) := by
      rw [mul_assoc (1-Real.exp (-u))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃ hd.le) (by positivity)
    _ = _ := by ring

theorem psi_growth {w : ℂ} (hw : 1/4 ≤ w.re) :
    ‖Complex.digamma w‖ ≤ 129 * (1 + ‖w‖) := by
  have hint := (integrableOn_exp_mul_Ioi (by norm_num : (-1/8:ℝ)<0) 0).integrable.const_mul
    (16 * ‖w-1‖)
  have h : ‖∫ u in Set.Ioi (0:ℝ), psiExp w u‖ ≤
      ∫ u in Set.Ioi (0:ℝ), 16 * ‖w-1‖ * Real.exp ((-1/8)*u) := by
    apply norm_integral_le_of_norm_le hint
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact psi_pointwise hw hu
  rw [(psi_exp_value (show 0 < w.re by linarith)).2,integral_const_mul,
    integral_exp_mul_Ioi (by norm_num : (-1/8:ℝ)<0),mul_zero,Real.exp_zero] at h
  have hg : ‖(Real.eulerMascheroniConstant:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith [Real.one_half_lt_eulerMascheroniConstant,
      Real.eulerMascheroniConstant_lt_two_thirds]
  have ht := norm_sub_le (Complex.digamma w + Real.eulerMascheroniConstant)
    (Real.eulerMascheroniConstant:ℂ)
  rw [add_sub_cancel_right] at ht
  linarith [norm_sub_le w 1, norm_one (α := ℂ), norm_nonneg w]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms psi_exp_negative
#print axioms psi_exp_difference
#print axioms psi_denom
#print axioms psi_pointwise
#print axioms psi_growth
