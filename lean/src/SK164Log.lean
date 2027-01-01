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

private def oldExpLi (t : ℝ) : ℝ := ∫ u in (2:ℝ)..t, 1 / log u

private theorem oldExpLi_deriv {t : ℝ} (ht : 2 ≤ t) :
    HasDerivAt oldExpLi (1 / log t) t := by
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

private theorem oldExpLi_main {t d : ℝ} (ht : 2 ≤ t) :
    HasDerivAt (fun u : ℝ => log u * (d * oldExpLi u) - d * u)
      (t⁻¹ * (d * oldExpLi t)) t := by
  have ht0 : 0 < t := by linarith
  have hl := Real.log_pos (one_lt_two.trans_le ht)
  have h := ((Real.hasDerivAt_log ht0.ne').fun_mul
    ((oldExpLi_deriv ht).const_mul d)).fun_sub ((hasDerivAt_id' t).const_mul d)
  convert h using 1
  field_simp
  ring

private theorem oldExpLi_endpoint {b : ℝ} (hb : 0 < b) :
    ∀ᶠ t : ℝ in atTop, log t * exp (-(b+b) * √(log t)) ≤ exp (-b * √(log t)) := by
  have h1 : Tendsto (fun t : ℝ => b * √(log t)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).const_mul_atTop hb
  have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp h1
  filter_upwards [eventually_gt_atTop 1,h2.eventually (ge_mem_nhds (pow_pos hb 2))] with t ht hs
  have hl := log_pos ht
  dsimp only [Function.comp_apply] at hs
  rw [mul_pow, Real.sq_sqrt hl.le, ← neg_mul, mul_assoc] at hs
  have hlo : log t * exp (-b * √(log t)) ≤ 1 :=
    (mul_le_mul_iff_right₀ (pow_pos hb 2)).mp (by rw [mul_one]; exact hs)
  rw [show -(b+b) = -b + -b by ring, add_mul, Real.exp_add, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hlo (exp_pos _).le).trans_eq (one_mul _)

private theorem oldExpLi_major {t b K : ℝ} (ht : 0 < t) (hl : 0 < log t) :
    HasDerivAt (fun u : ℝ => K * u * exp (-b * √(log u)))
      (K * (1 - b / (2 * √(log t))) * exp (-b * √(log t))) t := by
  have h := ((hasDerivAt_id' t).const_mul K).fun_mul
    ((((Real.hasDerivAt_log ht.ne').sqrt hl.ne').const_mul (-b)).exp)
  convert h using 1
  have h1 := Real.sqrt_pos.mpr hl
  field_simp
  ring

private theorem oldExpLi_integral (a : ℕ → ℝ) (d b C K x y : ℝ)
    (hb : 0 < b) (hC : 0 < C) (hK : 2 * C ≤ K) (hx : 2 ≤ x)
    (hlog : b ≤ √(log x)) (hxy : x ≤ y)
    (h : ∀ t : ℝ, x ≤ t →
      |(∑ n ∈ Icc 0 ⌊t⌋₊, a n) - d * oldExpLi t| ≤ C * t * exp (-(b+b) * √(log t)))
    (hint : IntegrableOn (deriv log) (Set.Icc x y)) :
    |(∫ t in Set.Ioc x y, deriv log t * ∑ n ∈ Icc 0 ⌊t⌋₊, a n) -
      ((log y * (d * oldExpLi y) - d * y) - (log x * (d * oldExpLi x) - d * x))| ≤
      K * y * exp (-b * √(log y)) - K * x * exp (-b * √(log x)) := by
  have hx0 : 0 < x := by linarith
  have ht (t : ℝ) (ht : t ∈ Set.Icc x y) := hx.trans ht.1
  have hp (t : ℝ) (ht : t ∈ Set.Icc x y) := hx0.trans_le ht.1
  have hl (t : ℝ) (ht : t ∈ Set.Icc x y) := hlog.trans (Real.sqrt_le_sqrt (Real.log_le_log hx0 ht.1))
  have hc (t : ℝ) (ht : t ∈ Set.Icc x y) : 0 < log t := log_pos (one_lt_two.trans_le (hx.trans ht.1))
  let f := fun t : ℝ => t⁻¹ * (d * oldExpLi t)
  let g := fun t : ℝ => K * (1 - b / (2 * √(log t))) * exp (-b * √(log t))
  have cl : ContinuousOn log (Set.Icc x y) :=
    continuousOn_id.log (fun t ht => (hp t ht).ne')
  have cp : ContinuousOn oldExpLi (Set.Icc x y) :=
    fun t hi => (oldExpLi_deriv (ht t hi)).continuousAt.continuousWithinAt
  have cf : ContinuousOn f (Set.Icc x y) :=
    (continuousOn_id.inv₀ (fun t ht => (hp t ht).ne')).mul (continuousOn_const.mul cp)
  have cg : ContinuousOn g (Set.Icc x y) :=
    (continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.div
      (continuousOn_const.mul cl.sqrt) (fun t hi => mul_ne_zero two_ne_zero
        (Real.sqrt_pos.mpr (hc t hi)).ne')))).mul (continuousOn_const.mul cl.sqrt).rexp
  have hf : (∫ t in Set.Ioc x y, f t) =
      (log y * (d * oldExpLi y) - d * y) - (log x * (d * oldExpLi x) - d * x) := by
    rw [← intervalIntegral.integral_of_le hxy]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ => log u * (d * oldExpLi u) - d * u) ?_ (cf.intervalIntegrable_of_Icc hxy)
    rw [Set.uIcc_of_le hxy]
    exact fun t hi => oldExpLi_main (ht t hi)
  have hg : (∫ t in Set.Ioc x y, g t) = K * y * exp (-b * √(log y)) - K * x * exp (-b * √(log x)) := by
    rw [← intervalIntegral.integral_of_le hxy]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ => K * u * exp (-b * √(log u))) ?_ (cg.intervalIntegrable_of_Icc hxy)
    rw [Set.uIcc_of_le hxy]
    exact fun t hi => oldExpLi_major (hp t hi) (hc t hi)
  have h1 := (integrableOn_mul_sum_Icc a (m := 0) hx0.le hint).mono_set Set.Ioc_subset_Icc_self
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
  rw [Real.deriv_log, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr ht0)]
  calc
    _ ≤ t⁻¹ * (C * t * exp (-(b+b) * √(log t))) :=
        mul_le_mul_of_nonneg_left (h t hi.1.le) (inv_nonneg.mpr ht0.le)
    _ = C * exp (-(b+b) * √(log t)) := by field_simp
    _ ≤ _ := mul_le_mul hm (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by linarith) hl0.le)) (exp_pos _).le (hC.le.trans hm)

private def oldExpLi_base (a : ℕ → ℝ) (d x : ℝ) : ℝ :=
  (∑ n ∈ range (⌊x⌋₊ + 1), a n * Real.log n) - d * x -
    log x * ((∑ n ∈ Icc 0 ⌊x⌋₊, a n) - d * oldExpLi x)

private theorem oldExpLi_bound (a : ℕ → ℝ) (d b C K x y : ℝ)
    (hb : 0 < b) (hC : 0 < C) (hK : 2 * C ≤ K) (hx : 2 ≤ x)
    (hlog : b ≤ √(log x)) (hxy : x ≤ y)
    (h : ∀ t : ℝ, x ≤ t →
      |(∑ n ∈ Icc 0 ⌊t⌋₊, a n) - d * oldExpLi t| ≤ C * t * exp (-(b+b) * √(log t)))
    (hend : log y * exp (-(b+b) * √(log y)) ≤ exp (-b * √(log y)))
    (hbase : |oldExpLi_base a d x| ≤ K * x * exp (-b * √(log x))) :
    |(∑ n ∈ range (⌊y⌋₊ + 1), a n * log n) - d * y| ≤ (K + C) * (y * exp (-b * √(log y))) := by
  have hx0 : 0 < x := by linarith
  have hly : 0 < log y := log_pos (one_lt_two.trans_le (hx.trans hxy))
  have hint : IntegrableOn (deriv log) (Set.Icc x y) := by
    rw [Real.deriv_log']
    exact (continuousOn_id.inv₀ (fun t hi => (hx0.trans_le hi.1).ne')).integrableOn_Icc
  have hw := oldExpLi_integral a d b C K x y hb hC hK hx hlog hxy h hint
  have hu : |log y * ((∑ n ∈ Icc 0 ⌊y⌋₊, a n) - d * oldExpLi y)| ≤ C * y * exp (-b * √(log y)) := by
    rw [abs_mul, abs_of_pos hly]
    have hy0 := hx0.trans_le hxy
    refine (mul_le_mul_of_nonneg_left (h y hxy) hly.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hend (mul_nonneg hC.le hy0.le)
  have he := sum_mul_eq_sub_sub_integral_mul a hx0.le hxy
    (fun t ht => (Real.hasDerivAt_log (hx0.trans_le ht.1).ne').differentiableAt) hint
  have hi : Ioc ⌊x⌋₊ ⌊y⌋₊ = Ico (⌊x⌋₊ + 1) (⌊y⌋₊ + 1) := by
    ext i
    rw [mem_Ioc, mem_Ico, Nat.succ_le_iff, Nat.lt_succ_iff]
  have hs : (∑ k ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, log k * a k) =
      (∑ k ∈ range (⌊y⌋₊ + 1), a k * log k) - ∑ k ∈ range (⌊x⌋₊ + 1), a k * log k := by
    rw [hi, ← sum_Ico_eq_sub (fun k : ℕ => a k * log k)
      (Nat.succ_le_succ (Nat.floor_le_floor hxy))]
    exact sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [hs] at he
  unfold oldExpLi_base at hbase
  rw [add_mul, ← mul_assoc K, ← mul_assoc C]
  exact abs_le.mpr ⟨by linarith only [he, (abs_le.mp hw).2, (abs_le.mp hu).1, (abs_le.mp hbase).1],
    by linarith only [he, (abs_le.mp hw).1, (abs_le.mp hu).2, (abs_le.mp hbase).2]⟩

/-- The first partial summation in Windows 9.6. The logarithm at the right
endpoint costs half the exponential rate. The left endpoint and the whole
finite initial segment are absorbed in the constant. -/
theorem old_log_exp (a : ℕ → ℝ) (d c C : ℝ) (hc : 0 < c) (hC : 0 < C)
    (h : ∀ᶠ t : ℝ in atTop, |(∑ n ∈ range (⌊t⌋₊ + 1), a n) -
      d * (∫ u in (2:ℝ)..t, 1 / Real.log u)| ≤ C * t * Real.exp (-(c * Real.sqrt (Real.log t)))) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ t : ℝ, 2 ≤ t →
      |(∑ n ∈ range (⌊t⌋₊ + 1), a n * Real.log n) - d * t| ≤
        B * (t * Real.exp (-b * Real.sqrt (Real.log t))) := by
  let b := c / 2
  have hb : 0 < b := by unfold b; positivity
  have hbc : b+b = c := by unfold b; ring
  have hs := Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  obtain ⟨x,ha,hx,hlog,hend⟩ := ((eventually_forall_ge_atTop.mpr h).and
    ((eventually_ge_atTop (2:ℝ)).and ((hs.eventually (eventually_ge_atTop b)).and
      (eventually_forall_ge_atTop.mpr (oldExpLi_endpoint hb))))).exists
  have hx0 : 0 < x := by linarith
  let K := max (2*C) (|oldExpLi_base a d x| / (x * exp (-b * √(log x))))
  have hK : 2*C ≤ K := le_max_left _ _
  have hbase : |oldExpLi_base a d x| ≤ K * x * exp (-b * √(log x)) := by
    rw [mul_assoc]
    exact (div_le_iff₀ (by positivity : 0 < x * exp (-b * √(log x)))).mp (le_max_right _ _)
  let M := (∑ n ∈ range (⌊x⌋₊+1), |a n * log n|) + |d| * x
  let B := max (K+C) (M / exp (-b * √(log x)))
  have hB : K+C ≤ B := le_max_left _ _
  have hB0 : 0 < B := by linarith only [hB,hK,hC]
  refine ⟨b,B,hb,hB0,fun t ht => ?_⟩
  have ht1 := one_lt_two.trans_le ht
  have ht0 := zero_lt_one.trans ht1
  rcases le_total x t with hxt|htx
  · refine (oldExpLi_bound a d b C K x t hb hC hK hx hlog hxt ?_ (hend t hxt)
      hbase).trans (mul_le_mul_of_nonneg_right hB (by positivity))
    intro u hu
    have hr : range (⌊u⌋₊ + 1) = Icc 0 ⌊u⌋₊ :=
      Nat.range_eq_Icc_zero_sub_one _ (Nat.succ_ne_zero _)
    rw [← hr, hbc, neg_mul]
    exact ha u hu
  · calc
      _ ≤ |(∑ n ∈ range (⌊t⌋₊ + 1), a n * log n)| + |d*t| := abs_sub _ _
      _ ≤ M := by
        unfold M
        rw [abs_mul,abs_of_pos ht0]
        apply add_le_add _ (mul_le_mul_of_nonneg_left htx (abs_nonneg _))
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum_of_subset_of_nonneg
          (range_mono (Nat.succ_le_succ (Nat.floor_le_floor htx))) (fun n _ _ => abs_nonneg _))
      _ ≤ B * exp (-b * √(log x)) := (div_le_iff₀ (exp_pos _)).mp (le_max_right _ _)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hB0.le
        refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
          (Real.sqrt_le_sqrt (Real.log_le_log ht0 htx)) (neg_nonpos.mpr hb.le))).trans ?_
        exact le_mul_of_one_le_left (exp_pos _).le ht1.le

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.old_log_exp
