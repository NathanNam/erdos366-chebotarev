import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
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

/-- Upper primitive for the signed integral in Abel's formula.
Its error term is decreasing, so it can be estimated at the left endpoint. -/
private theorem old_abel_primitive {d C t : ℝ} (ht : 0 < t) (hl : 0 < log t) :
    HasDerivAt (fun u : ℝ => -d * log u - (C/5) / (log u)^5)
      (-d / t + C / t / (log t)^6) t := by
  have hd := Real.hasDerivAt_log ht.ne'
  have h := (hd.const_mul (-d)).fun_sub
    ((hasDerivAt_const t (C/5)).fun_div (hd.fun_pow 5) (pow_ne_zero 5 hl.ne'))
  convert h using 1
  norm_num
  field_simp
  ring

private theorem old_abel_integral (a : ℕ → ℝ) (d C x y : ℝ)
    (hx : 0 < x) (hlog : 0 < log x) (hxy : x ≤ y)
    (ha : ∀ t : ℝ, x ≤ t →
      d * t - C * t / (log t)^6 ≤ ∑ n ∈ Icc 0 ⌊t⌋₊, a n)
    (hint : IntegrableOn (deriv (fun t : ℝ => t⁻¹)) (Set.Icc x y)) :
    (∫ t in Set.Ioc x y, deriv (fun u : ℝ => u⁻¹) t * ∑ n ∈ Icc 0 ⌊t⌋₊, a n) ≤
      (-d * log y - (C/5) / (log y)^5) - (-d * log x - (C/5) / (log x)^5) := by
  have ht (t : ℝ) (h : t ∈ Set.Icc x y) : t ≠ 0 := (hx.trans_le h.1).ne'
  have hl (t : ℝ) (h : t ∈ Set.Icc x y) : 0 < log t :=
    hlog.trans_le (Real.log_le_log hx h.1)
  let f := fun t : ℝ => -d / t + C / t / (log t)^6
  have cont : ContinuousOn f (Set.Icc x y) :=
    (continuousOn_const.div continuousOn_id ht).add
      ((continuousOn_const.div continuousOn_id ht).div
        ((continuousOn_id.log ht).pow 6) (fun t h => pow_ne_zero 6 (hl t h).ne'))
  have hf : IntegrableOn f (Set.Icc x y) := cont.integrableOn_Icc
  have hd : ∀ t ∈ Set.uIcc x y,
      HasDerivAt (fun u : ℝ => -d * log u - (C/5) / (log u)^5) (f t) t := by
    rw [Set.uIcc_of_le hxy]
    exact fun t h => old_abel_primitive (hx.trans_le h.1) (hl t h)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hxy).mpr hf)
  rw [intervalIntegral.integral_of_le hxy] at he
  apply le_trans _ he.le
  refine setIntegral_mono_on
    ((integrableOn_mul_sum_Icc a hx.le hint).mono_set Set.Ioc_subset_Icc_self)
    (hf.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc ?_
  intro t h
  have hpos := hx.trans h.1
  have hlogt := hl t (Set.Ioc_subset_Icc_self h)
  rw [deriv_inv]
  apply le_trans (mul_le_mul_of_nonpos_left (ha t h.1.le) (by simp [sq_nonneg]))
  unfold f
  exact le_of_eq (by field_simp; ring)

/-- Partial summation for a closed interval. Nonnegativity is needed only to
restore the left endpoint omitted in the half-open summation formula. -/
private theorem old_abel_bound (a : ℕ → ℝ) (d C x y : ℝ)
    (ha : ∀ n, 0 ≤ a n) (hc : 0 < C)
    (hx : 0 < x) (hlog : 1 ≤ log x) (hxy : x ≤ y)
    (h : ∀ t : ℝ, x ≤ t →
      |(∑ n ∈ range (⌊t⌋₊ + 1), a n) - d * t| ≤ C * t / (log t)^6) :
    d * log (y/x) - 3 * (C / (log x)^5) ≤
      ∑ n ∈ range (⌊y⌋₊ + 1) with (Nat.cast n : ℝ) ∈ Set.Icc x y, a n / n := by
  have hy := hx.trans_le hxy
  have hlogx := zero_lt_one.trans_le hlog
  have hlogy := hlogx.trans_le (Real.log_le_log hx hxy)
  have hA (t : ℝ) (ht : x ≤ t) :
      |(∑ n ∈ Icc 0 ⌊t⌋₊, a n) - d * t| ≤ C * t / (log t)^6 := by
    have hs : range (⌊t⌋₊ + 1) = Icc 0 ⌊t⌋₊ :=
      Nat.range_eq_Icc_zero_sub_one _ (Nat.succ_ne_zero _)
    rw [← hs]
    exact h t ht
  have hf : IntegrableOn (deriv (fun t : ℝ => t⁻¹)) (Set.Icc x y) := by
    rw [deriv_inv']
    exact ((continuousOn_id.pow 2).inv₀
      (fun t h => pow_ne_zero 2 (hx.trans_le h.1).ne')).neg.integrableOn_Icc
  have hi := old_abel_integral a d C x y hx hlogx hxy
    (fun t ht => by linarith only [(abs_le.mp (hA t ht)).1]) hf
  have hu (t : ℝ) (ht : x ≤ t) :
      |t⁻¹ * (∑ n ∈ Icc 0 ⌊t⌋₊, a n) - d| ≤ C / (log x)^5 := by
    have ht' := hx.trans_le ht
    have h1 := (pow_le_pow_right₀ hlog (show 5 ≤ 6 by decide)).trans
      (pow_le_pow_left₀ hlogx.le (Real.log_le_log hx ht) 6)
    calc
      _ = |(∑ n ∈ Icc 0 ⌊t⌋₊, a n) - d * t| / t := by
        conv_lhs => rw [inv_mul_eq_div, ← mul_div_cancel_right₀ d ht'.ne', ← sub_div,
          abs_div, abs_of_pos ht']
      _ ≤ (C * t / (log t)^6) / t := div_le_div_of_nonneg_right (hA t ht) ht'.le
      _ = C / (log t)^6 := by rw [div_right_comm, mul_div_cancel_right₀ _ ht'.ne']
      _ ≤ _ := div_le_div_of_nonneg_left hc.le (by positivity) h1
  have he := sum_mul_eq_sub_sub_integral_mul a hx.le hxy
    (fun t ht => (hasDerivAt_inv (hx.trans_le ht.1).ne').differentiableAt) hf
  have hy0 : 0 ≤ C / 5 / (log y)^5 := by positivity
  have hx0 : C / 5 / (log x)^5 ≤ C / (log x)^5 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  calc
    _ ≤ ∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, (n : ℝ)⁻¹ * a n := by
      rw [he, Real.log_div hy.ne' hx.ne']
      linarith only [(abs_le.mp (hu x le_rfl)).2, (abs_le.mp (hu y hxy)).1, hi, hx0, hy0]
    _ ≤ _ := by
      simp only [inv_mul_eq_div]
      refine sum_le_sum_of_subset_of_nonneg ?_
        (fun i _ _ => div_nonneg (ha i) (Nat.cast_nonneg _))
      intro i hmem
      obtain ⟨hi₁,hi₂⟩ := mem_Ioc.mp hmem
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hi₂),
        ((Nat.floor_lt hx.le).mp hi₁).le, (Nat.le_floor_iff hy.le).mp hi₂⟩

/-- A prefix estimate with six logarithms of saving controls the weighted sum
uniformly for all closed intervals above exp(G/2), without a ceiling on y. -/
theorem old_abel (a : ℕ → ℝ) (d C : ℝ) (ha : ∀ n, 0 ≤ a n) (hC : 0 < C)
    (h : ∀ᶠ t : ℝ in atTop, |(∑ n ∈ range (⌊t⌋₊ + 1), a n) - d * t| ≤ C * t / (log t)^6) :
    ∀ᶠ G : ℕ in atTop, ∀ x y : ℝ, Real.exp ((G : ℝ)/2) ≤ x → x ≤ y →
      d * Real.log (y/x) - 1 / (G : ℝ)^4 ≤
        ∑ n ∈ range (⌊y⌋₊ + 1) with (Nat.cast n : ℝ) ∈ Set.Icc x y, a n / n := by
  have H := (tendsto_natCast_atTop_atTop (R := ℝ))
  have H' := Real.tendsto_exp_atTop.comp (H.atTop_div_const zero_lt_two)
  filter_upwards [H'.eventually (eventually_forall_ge_atTop.mpr h),
    H.eventually (eventually_ge_atTop (96*C)), H.eventually (eventually_ge_atTop 2)]
    with G hG h₁ h₂
  intro x y hx hxy
  have hx0 := (Real.exp_pos _).trans_le hx
  have hlog := (Real.le_log_iff_exp_le hx0).mpr hx
  have hg : 1 ≤ (G : ℝ)/2 := by linarith
  have hgp := zero_lt_one.trans_le hg
  apply le_trans _ (old_abel_bound a d C x y ha hC hx0 (hg.trans hlog) hxy
    (fun t ht => hG t (hx.trans ht)))
  apply sub_le_sub_left
  calc
    _ ≤ 3 * (C / ((G:ℝ)/2)^5) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hC.le (by positivity) (pow_le_pow_left₀ hgp.le hlog 5))
      (by norm_num)
    _ ≤ _ := by
      have hg0 : 0 < (G : ℝ) := by linarith
      field_simp
      linarith

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.old_abel
