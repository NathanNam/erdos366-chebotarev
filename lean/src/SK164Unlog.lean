import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.SpecialFunctions.Sqrt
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

private def oldUnLi (t : ℝ) : ℝ := ∫ u in (2:ℝ)..t, 1 / log u

private theorem oldUnLi_deriv {t : ℝ} (ht : 2 ≤ t) :
    HasDerivAt oldUnLi (1 / log t) t := by
  have h0 (u : ℝ) (h : u ∈ Set.Icc 2 t) : 1 < u := one_lt_two.trans_le h.1
  have hc : ContinuousOn (fun u : ℝ => 1 / log u) (Set.Icc 2 t) :=
    continuousOn_const.div
      (continuousOn_id.log (fun u h => (zero_lt_one.trans (h0 u h)).ne'))
      (fun u h => (Real.log_pos (h0 u h)).ne')
  apply intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable_of_Icc ht)
  · exact (measurable_const.div Real.measurable_log).stronglyMeasurable.stronglyMeasurableAtFilter
  · exact continuousAt_const.div (Real.continuousAt_log (by linarith))
      (Real.log_pos (one_lt_two.trans_le ht)).ne'

private def oldUnF (t : ℝ) := 1 / log t

private theorem oldUnD {t : ℝ} (ht : 2 ≤ t) :
    HasDerivAt oldUnF (-(t⁻¹ / (log t)^2)) t := by
  have ht0 : 0 < t := by linarith
  have hl := Real.log_pos (one_lt_two.trans_le ht)
  have h := (hasDerivAt_const t (1:ℝ)).fun_div (Real.hasDerivAt_log ht0.ne') hl.ne'
  unfold oldUnF
  convert h using 1
  simp only [zero_mul,one_mul,zero_sub,neg_div]

private theorem oldUnLi_main {t d : ℝ} (ht : 2 ≤ t) :
    HasDerivAt (fun u : ℝ => oldUnF u * (d * u) - d * oldUnLi u)
      (deriv oldUnF t * (d * t)) t := by
  have h := ((oldUnD ht).fun_mul ((hasDerivAt_id' t).const_mul d)).fun_sub
    ((oldUnLi_deriv ht).const_mul d)
  convert h using 1
  rw [(oldUnD ht).deriv]
  unfold oldUnF
  ring

private theorem oldUnLi_major {t b K : ℝ} (ht : 0 < t) (hl : 0 < log t) :
    HasDerivAt (fun u : ℝ => K * u * exp (-b * √(log u)))
      (K * (1 - b / (2 * √(log t))) * exp (-b * √(log t))) t := by
  have h := ((hasDerivAt_id' t).const_mul K).fun_mul
    ((((Real.hasDerivAt_log ht.ne').sqrt hl.ne').const_mul (-b)).exp)
  convert h using 1
  have h1 := Real.sqrt_pos.mpr hl
  field_simp
  ring

private theorem oldUnLi_integral (a : ℕ → ℝ) (d b C K x y : ℝ)
    (hxL : 1 ≤ log x) (hC : 0 < C) (hK : 2 * C ≤ K) (hx : 2 ≤ x)
    (hlog : b ≤ √(log x)) (hxy : x ≤ y)
    (h : ∀ t : ℝ, x ≤ t →
      |(∑ n ∈ Icc 0 ⌊t⌋₊, a n) - d * t| ≤ C * (t * exp (-b * √(log t))))
    (hintContinuous : ContinuousOn (deriv oldUnF) (Set.Icc x y)) :
    |(∫ t in Set.Ioc x y, deriv oldUnF t * ∑ n ∈ Icc 0 ⌊t⌋₊, a n) -
      ((oldUnF y * (d * y) - d * oldUnLi y) - (oldUnF x * (d * x) - d * oldUnLi x))| ≤
      K * y * exp (-b * √(log y)) - K * x * exp (-b * √(log x)) := by
  have hx0 : 0 < x := by linarith
  have ht (t : ℝ) (ht : t ∈ Set.Icc x y) := hx.trans ht.1
  have hp (t : ℝ) (ht : t ∈ Set.Icc x y) := hx0.trans_le ht.1
  have hl (t : ℝ) (ht : t ∈ Set.Icc x y) := hlog.trans (Real.sqrt_le_sqrt (Real.log_le_log hx0 ht.1))
  have hc (t : ℝ) (ht : t ∈ Set.Icc x y) : 0 < log t := log_pos (one_lt_two.trans_le (hx.trans ht.1))
  let f := fun t : ℝ => deriv oldUnF t * (d * t)
  let g := fun t : ℝ => K * (1 - b / (2 * √(log t))) * exp (-b * √(log t))
  have cl : ContinuousOn log (Set.Icc x y) :=
    continuousOn_id.log (fun t ht => (hp t ht).ne')
  have cf : ContinuousOn f (Set.Icc x y) :=
    hintContinuous.mul (continuousOn_const.mul continuousOn_id)
  have cg : ContinuousOn g (Set.Icc x y) :=
    (continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.div
      (continuousOn_const.mul cl.sqrt) (fun t hi => mul_ne_zero two_ne_zero
        (Real.sqrt_pos.mpr (hc t hi)).ne')))).mul (continuousOn_const.mul cl.sqrt).rexp
  have hf : (∫ t in Set.Ioc x y, f t) =
      (oldUnF y * (d * y) - d * oldUnLi y) - (oldUnF x * (d * x) - d * oldUnLi x) := by
    rw [← intervalIntegral.integral_of_le hxy]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ => oldUnF u * (d * u) - d * oldUnLi u) ?_ (cf.intervalIntegrable_of_Icc hxy)
    rw [Set.uIcc_of_le hxy]
    exact fun t hi => oldUnLi_main (ht t hi)
  have hg : (∫ t in Set.Ioc x y, g t) = K * y * exp (-b * √(log y)) - K * x * exp (-b * √(log x)) := by
    rw [← intervalIntegral.integral_of_le hxy]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ => K * u * exp (-b * √(log u))) ?_ (cg.intervalIntegrable_of_Icc hxy)
    rw [Set.uIcc_of_le hxy]
    exact fun t hi => oldUnLi_major (hp t hi) (hc t hi)
  have h1 := (integrableOn_mul_sum_Icc a (m := 0) hx0.le hintContinuous.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have h2 : IntegrableOn f (Set.Ioc x y) := cf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have h3 : IntegrableOn g (Set.Ioc x y) := cg.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [← hf, ← hg, ← integral_sub h1 h2]
  apply abs_integral_le_integral_abs.trans
  refine setIntegral_mono_on (Integrable.abs (Integrable.sub h1 h2)) h3 measurableSet_Ioc ?_
  intro t hi
  have hit := Set.Ioc_subset_Icc_self hi
  have ht0 := hp t hit
  have hl0 := Real.sqrt_pos.mpr (hc t hit)
  have hhalf : b / (2 * √(log t)) ≤ 1 / 2 :=
    (div_le_iff₀ (by positivity : 0 < 2 * √(log t))).mpr (by linarith only [hl t hit])
  have hm : C ≤ K * (1 - b / (2 * √(log t))) := by
    have hK0 : 0 ≤ K := by linarith
    linarith only [hK,mul_le_mul_of_nonneg_left hhalf hK0]
  unfold f g
  have hlg : 1 ≤ log t := hxL.trans (Real.log_le_log hx0 hit.1)
  have hlt : 1 ≤ (log t)^2 := one_le_pow₀ hlg
  rw [(oldUnD (ht t hit)).deriv, ← mul_sub, abs_mul, abs_neg,
    abs_of_nonneg (div_nonneg (inv_nonneg.mpr ht0.le) (sq_nonneg _))]
  calc
    _ ≤ t⁻¹ * (C * (t * exp (-b * √(log t)))) :=
      mul_le_mul (div_le_self (inv_nonneg.mpr ht0.le) hlt)
        (h t hi.1.le) (abs_nonneg _) (inv_nonneg.mpr ht0.le)
    _ = C * exp (-b * √(log t)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hm (exp_pos _).le

/-- The converse first partial summation. Invert the logarithmic
weight only above a fixed cutoff. Contributions from 0 and 1 are
included in the initial discrepancy, with no sign restriction. -/
theorem old_unlog_exp (a : ℕ → ℝ) (d c C : ℝ) (hc : 0 < c) (hC : 0 < C)
    (h : ∀ t : ℝ, 2 ≤ t →
      |(∑ n ∈ range (⌊t⌋₊ + 1), a n * Real.log n) - d * t| ≤
        C * (t * Real.exp (-c * Real.sqrt (Real.log t)))) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ᶠ t : ℝ in atTop,
      |(∑ n ∈ range (⌊t⌋₊+1), a n) - d * (∫ u in (2:ℝ)..t, 1 / Real.log u)| ≤
        B * t * Real.exp (-(b * Real.sqrt (Real.log t))) := by
  let w := fun n : ℕ => a n * log n
  have hs := Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  obtain ⟨x,hx,hlog,hxL⟩ := ((eventually_ge_atTop (2:ℝ)).and
    ((hs.eventually (eventually_ge_atTop c)).and
      (Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)))).exists
  have hx0 : 0 < x := by linarith
  let F := (∑ n ∈ range (⌊x⌋₊ + 1), a n) - d * oldUnLi x -
    oldUnF x * ((∑ n ∈ Icc 0 ⌊x⌋₊, w n) - d * x)
  let K := max (2*C) (|F| / (x * exp (-c * √(log x))))
  have hK : 2*C ≤ K := le_max_left _ _
  have hbase : |F| ≤ K * x * exp (-c * √(log x)) := by
    rw [mul_assoc]
    exact (div_le_iff₀ (by positivity : 0 < x * exp (-c * √(log x)))).mp (le_max_right _ _)
  refine ⟨c,K+C,hc,by linarith only [hK,hC],?_⟩
  filter_upwards [eventually_ge_atTop x] with y hxy
  have hly : 1 ≤ log y := hxL.trans (Real.log_le_log hx0 hxy)
  have hi (t : ℝ) (ht : x ≤ t) :
      |(∑ n ∈ Icc 0 ⌊t⌋₊, w n) - d * t| ≤ C * (t * exp (-c * √(log t))) := by
    have hr : range (⌊t⌋₊ + 1) = Icc 0 ⌊t⌋₊ :=
      Nat.range_eq_Icc_zero_sub_one _ (Nat.succ_ne_zero _)
    rw [← hr]
    exact h t (hx.trans ht)
  have hint : ContinuousOn (deriv oldUnF) (Set.Icc x y) := by
    have ht (t : ℝ) (ht : t ∈ Set.Icc x y) := hx.trans ht.1
    have hp (t : ℝ) (ht : t ∈ Set.Icc x y) := hx0.trans_le ht.1
    have hl (t : ℝ) (ht : t ∈ Set.Icc x y) := Real.log_pos (one_lt_two.trans_le (hx.trans ht.1))
    have cl : ContinuousOn log (Set.Icc x y) :=
      continuousOn_id.log (fun t ht => (hp t ht).ne')
    have hh : ContinuousOn (fun t : ℝ => -(t⁻¹ / (log t)^2)) (Set.Icc x y) :=
      ((continuousOn_id.inv₀ (fun t ht => (hp t ht).ne')).div
        (cl.pow 2) (fun t h => pow_ne_zero 2 (hl t h).ne')).neg
    exact hh.congr fun t h => (oldUnD (ht t h)).deriv
  have hw := oldUnLi_integral w d c C K x y hxL hC hK hx hlog hxy hi hint
  have hu : |oldUnF y * ((∑ n ∈ Icc 0 ⌊y⌋₊, w n) - d * y)| ≤ C * (y * exp (-c * √(log y))) := by
    have hly0 := zero_lt_one.trans_le hly
    rw [oldUnF,abs_mul,abs_of_pos (one_div_pos.mpr hly0)]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (div_le_self zero_le_one hly)).trans (hi y hxy)
  have he := sum_mul_eq_sub_sub_integral_mul w hx0.le hxy
    (fun t ht => (oldUnD (hx.trans ht.1)).differentiableAt) hint.integrableOn_Icc
  have hI : Ioc ⌊x⌋₊ ⌊y⌋₊ = Ico (⌊x⌋₊ + 1) (⌊y⌋₊ + 1) := by
    ext i
    rw [mem_Ioc, mem_Ico, Nat.succ_le_iff, Nat.lt_succ_iff]
  have heq : (∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, oldUnF n * w n) =
      (∑ n ∈ range (⌊y⌋₊ + 1), a n) - ∑ n ∈ range (⌊x⌋₊ + 1), a n := by
    rw [← sum_Ico_eq_sub a (Nat.succ_le_succ (Nat.floor_le_floor hxy)),← hI]
    refine sum_congr rfl fun n hn => ?_
    have hn0 := one_lt_two.trans_le (hx.trans ((Nat.floor_lt hx0.le).mp (mem_Ioc.mp hn).1).le)
    have hn1 := log_pos hn0
    unfold oldUnF w
    field_simp
  rw [heq] at he
  unfold F at hbase
  change |(∑ n ∈ range (⌊y⌋₊ + 1), a n) - d * oldUnLi y| ≤ _
  rw [← neg_mul,add_mul,add_mul]
  exact abs_le.mpr ⟨by linarith only [he, (abs_le.mp hw).2, (abs_le.mp hu).1, (abs_le.mp hbase).1],
    by linarith only [he, (abs_le.mp hw).1, (abs_le.mp hu).2, (abs_le.mp hbase).2]⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.old_unlog_exp
