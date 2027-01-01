import DilStrip

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open Complex (I)

def tempered (K : ℂ → ℂ) : Prop :=
  ∃ (C : ℝ) (k : ℕ), ∀ z : ℂ, 1/2 ≤ z.re → z.re ≤ 9/8 → 1 ≤ |z.im| →
    ‖K z‖ ≤ C * |z.im|^k

def smoothed (K : ℂ → ℂ) (η : ℝ) (z : ℂ) := Complex.exp ((η:ℂ)*z^2) * K z

theorem remainder_bound (H : ℂ → ℂ) (z : ℂ) (ht : 1 ≤ |z.im|) :
    ‖remainderWave H z‖ ≤ ‖H z‖ + (‖H 1‖ + ‖deriv H 1‖) / |z.im| := by
  have h : |z.im| ≤ ‖z-1‖ := by simpa using Complex.abs_im_le_norm (z-1)
  have hu : 1 ≤ ‖z-1‖ := ht.trans h
  have hv : ‖z-1‖ ≤ ‖z-1‖^2 := by nlinarith
  have hn : z ≠ 1 := sub_ne_zero.mp (norm_pos_iff.mp (zero_lt_one.trans_le hu))
  rw [remainder_formula H hn,add_div]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans ?_))
  · rw [norm_div,norm_pow]
    exact div_le_self (norm_nonneg _) (hu.trans hv)
  · rw [norm_div,norm_div,norm_pow]
    exact add_le_add (div_le_div_of_nonneg_left (norm_nonneg _) (zero_lt_one.trans_le ht) (h.trans hv))
      (div_le_div_of_nonneg_left (norm_nonneg _) (zero_lt_one.trans_le ht) h)

theorem smoothed_bound {η C : ℝ} {K : ℂ → ℂ} {k : ℕ} {z : ℂ} (he : 0 < η)
    (ha : 1/2 ≤ z.re) (hb : z.re ≤ 9/8) (ht : η⁻¹ ≤ |z.im|)
    (hk : ‖K z‖ ≤ C * |z.im|^k) :
    ‖smoothed K η z‖ ≤ C * Real.exp (η*4) * (|z.im|^k * Real.exp (-|z.im|)) := by
  have hx : z.re*z.re ≤ 4 := by nlinarith
  have hy : |z.im| ≤ η * (z.im * z.im) := by
    have h := (inv_le_iff_one_le_mul₀ he).mp ht
    nlinarith [mul_le_mul_of_nonneg_right h (abs_nonneg z.im),
      congrArg (η * ·) (sq_abs z.im)]
  have h : ((η:ℂ)*z^2).re ≤ η*4 + -|z.im| := by
    simp only [pow_two,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    linarith [mul_le_mul_of_nonneg_left hx he.le]
  rw [smoothed,norm_mul,Complex.norm_exp]
  refine (mul_le_mul (Real.exp_le_exp.mpr h) hk (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [Real.exp_add]
  ring

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms tempered
#print axioms smoothed
#print axioms remainder_bound
#print axioms smoothed_bound
