import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos366.Skeleton.Neutral
open MeasureTheory Filter Finset Real
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- Positive tail primitive, with derivative equal to the negative
of the exponential remainder divided by t. -/
private def oldAbelTail (c C t : ℝ) : ℝ :=
  (2*C / c^2) * ((1 + c * √(log t)) * exp (-c * √(log t)))

private theorem oldAbelTail_deriv {d c C t : ℝ} (hc : 0 < c) (ht : 0 < t) (hl : 0 < log t) :
    HasDerivAt (fun u : ℝ => -d * log u - oldAbelTail c C u)
      (-d / t + C * exp (-c * √(log t)) / t) t := by
  have hd := Real.hasDerivAt_log ht.ne'
  have hs := hd.sqrt hl.ne'
  have hp := Real.sqrt_pos.mpr hl
  have h := (hd.const_mul (-d)).fun_sub
    (((((hs.const_mul c).const_add 1).mul (hs.const_mul (-c)).exp)).const_mul (2*C/c^2))
  convert h using 1
  · rfl
  field_simp
  ring

private theorem oldAbelTail_nonneg {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (t : ℝ) :
    0 ≤ oldAbelTail c C t := by
  unfold oldAbelTail
  positivity

private theorem oldAbelTail_bound {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (t : ℝ) :
    oldAbelTail c C t ≤ (4*C/c^2) * exp (-(c/2) * √(log t)) := by
  have h : 1 + c * √(log t) ≤ 2 * exp (c/2 * √(log t)) := by
    linarith only [Real.add_one_le_exp (c/2 * √(log t))]
  unfold oldAbelTail
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h
    (Real.exp_pos (-c * √(log t))).le) (by positivity : 0 ≤ 2*C/c^2))
  rw [mul_assoc (2 : ℝ) (exp _) (exp _), ← Real.exp_add,
    show c/2 * √(log t) + -c * √(log t) = -(c/2) * √(log t) by ring]
  exact le_of_eq (by ring)

private theorem oldAbelTail_integral (a : ℕ → ℝ) (d c C x y : ℝ)
    (hc : 0 < c) (hx : 0 < x) (hlog : 0 < log x) (hxy : x ≤ y)
    (ha : ∀ t : ℝ, x ≤ t →
      d * t - C * (t * exp (-c * √(log t))) ≤ ∑ n ∈ Icc 0 ⌊t⌋₊, a n)
    (hint : IntegrableOn (deriv (fun t : ℝ => t⁻¹)) (Set.Icc x y)) :
    (∫ t in Set.Ioc x y, deriv (fun u : ℝ => u⁻¹) t * ∑ n ∈ Icc 0 ⌊t⌋₊, a n) ≤
      (-d * log y - oldAbelTail c C y) - (-d * log x - oldAbelTail c C x) := by
  have ht (t : ℝ) (h : t ∈ Set.Icc x y) : t ≠ 0 := (hx.trans_le h.1).ne'
  have hl (t : ℝ) (h : t ∈ Set.Icc x y) : 0 < log t :=
    hlog.trans_le (Real.log_le_log hx h.1)
  let f := fun t : ℝ => -d / t + C * exp (-c * √(log t)) / t
  have cont : ContinuousOn f (Set.Icc x y) :=
    (continuousOn_const.div continuousOn_id ht).add
      ((continuousOn_const.mul (continuousOn_const.mul
        (continuousOn_id.log ht).sqrt).rexp).div continuousOn_id ht)
  have hf : IntegrableOn f (Set.Icc x y) := cont.integrableOn_Icc
  have hd : ∀ t ∈ Set.uIcc x y,
      HasDerivAt (fun u : ℝ => -d * log u - oldAbelTail c C u) (f t) t := by
    rw [Set.uIcc_of_le hxy]
    exact fun t h => oldAbelTail_deriv hc (hx.trans_le h.1) (hl t h)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hxy).mpr hf)
  rw [intervalIntegral.integral_of_le hxy] at he
  apply le_trans _ he.le
  refine setIntegral_mono_on
    ((integrableOn_mul_sum_Icc a hx.le hint).mono_set Set.Ioc_subset_Icc_self)
    (hf.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc ?_
  intro t h
  have hpos := hx.trans h.1
  rw [deriv_inv]
  apply le_trans (mul_le_mul_of_nonpos_left (ha t h.1.le) (by simp [sq_nonneg]))
  unfold f
  exact le_of_eq (by field_simp; ring)

/-- The signed estimate works without positivity of the sequence.
The upper bound follows by applying it to the negative sequence. -/
private theorem oldAbelTail_lower (a : ℕ → ℝ) (d c C : ℝ) (hc : 0 < c) (hC : 0 < C)
    (h : ∀ t : ℝ, 2 ≤ t → |(∑ n ∈ range (⌊t⌋₊ + 1), a n) - d * t| ≤
      C * (t * exp (-c * √(log t))))
    (x y : ℝ) (hx : 2 ≤ x) (hxy : x ≤ y) :
    d * log (y/x) - (2*C + 4*C/c^2) * exp (-(c/2)* √(log x)) ≤
      ∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, (n : ℝ)⁻¹ * a n := by
  have hx0 := zero_lt_two.trans_le hx
  have hy := hx0.trans_le hxy
  have hlog := Real.log_pos (one_lt_two.trans_le hx)
  have hA (t : ℝ) (ht : x ≤ t) :
      |(∑ n ∈ Icc 0 ⌊t⌋₊, a n) - d * t| ≤ C * (t * exp (-c * √(log t))) := by
    have hs : range (⌊t⌋₊ + 1) = Icc 0 ⌊t⌋₊ :=
      Nat.range_eq_Icc_zero_sub_one _ (Nat.succ_ne_zero _)
    rw [← hs]
    exact h t (hx.trans ht)
  have hf : IntegrableOn (deriv (fun t : ℝ => t⁻¹)) (Set.Icc x y) := by
    rw [deriv_inv']
    exact ((continuousOn_id.pow 2).inv₀
      (fun t h => pow_ne_zero 2 (hx0.trans_le h.1).ne')).neg.integrableOn_Icc
  have hi := oldAbelTail_integral a d c C x y hc hx0 hlog hxy
    (fun t ht => by linarith only [(abs_le.mp (hA t ht)).1]) hf
  have hu (t : ℝ) (ht : x ≤ t) :
      |t⁻¹ * (∑ n ∈ Icc 0 ⌊t⌋₊, a n) - d| ≤ C * exp (-(c/2)* √(log x)) := by
    have ht' := hx0.trans_le ht
    calc
      _ = |(∑ n ∈ Icc 0 ⌊t⌋₊, a n) - d * t| / t := by
        conv_lhs => rw [inv_mul_eq_div, ← mul_div_cancel_right₀ d ht'.ne', ← sub_div,
          abs_div, abs_of_pos ht']
      _ ≤ (C * (t * exp (-c * √(log t)))) / t :=
        div_le_div_of_nonneg_right (hA t ht) ht'.le
      _ = C * exp (-c * √(log t)) := by field_simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hC.le
        rw [Real.exp_le_exp, neg_mul, neg_mul]
        apply neg_le_neg
        exact mul_le_mul (by linarith) (Real.sqrt_le_sqrt (Real.log_le_log hx0 ht))
          (Real.sqrt_nonneg _) hc.le
  have he := sum_mul_eq_sub_sub_integral_mul a hx0.le hxy
    (fun t ht => (hasDerivAt_inv (hx0.trans_le ht.1).ne').differentiableAt) hf
  rw [he, Real.log_div hy.ne' hx0.ne']
  linarith only [(abs_le.mp (hu x le_rfl)).2, (abs_le.mp (hu y hxy)).1, hi,
    oldAbelTail_nonneg hc hC y, oldAbelTail_bound hc hC x]

/-- Abel summation for the half-open interval (x,y], as used in Windows
8449–8454. The exponent c/2 and the error constant are independent of y. -/
theorem old_abel_exp (a : ℕ → ℝ) (d c C : ℝ) (hc : 0 < c) (hC : 0 < C)
    (h : ∀ t : ℝ, 2 ≤ t → |(∑ n ∈ range (⌊t⌋₊ + 1), a n) - d * t| ≤
      C * (t * Real.exp (-c * Real.sqrt (Real.log t)))) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ x y : ℝ, 2 ≤ x → x ≤ y →
      |(∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, (n:ℝ)⁻¹ * a n) - d * Real.log (y/x)| ≤
        B * Real.exp (-b * Real.sqrt (Real.log x)) := by
  refine ⟨c/2,2*C + 4*C/c^2, by positivity, by positivity, ?_⟩
  intro x y hx hxy
  have hn (t : ℝ) (ht : 2 ≤ t) :
      |(∑ n ∈ range (⌊t⌋₊ + 1), -a n) - -d * t| ≤ C * (t * exp (-c * √(log t))) := by
    rw [sum_neg_distrib,neg_mul,neg_sub_neg,abs_sub_comm]
    exact h t ht
  have hl := oldAbelTail_lower a d c C hc hC h x y hx hxy
  have hu := oldAbelTail_lower (fun n => -a n) (-d) c C hc hC hn x y hx hxy
  simp only [mul_neg, sum_neg_distrib] at hu
  exact abs_le.mpr ⟨by linarith only [hl],by linarith only [hu]⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.old_abel_exp
