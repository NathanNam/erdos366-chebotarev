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

private def oldLi (t : ℝ) : ℝ := ∫ u in (2:ℝ)..t, 1 / log u

private theorem oldLi_deriv {t : ℝ} (ht : 2 ≤ t) :
    HasDerivAt oldLi (1 / log t) t := by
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

private theorem oldLi_main {t d : ℝ} (ht : 2 ≤ t) :
    HasDerivAt (fun u : ℝ => log u * (d * oldLi u) - d * u)
      (t⁻¹ * (d * oldLi t)) t := by
  have ht0 : 0 < t := by linarith
  have hl := Real.log_pos (one_lt_two.trans_le ht)
  have h := ((Real.hasDerivAt_log ht0.ne').fun_mul
    ((oldLi_deriv ht).const_mul d)).fun_sub ((hasDerivAt_id' t).const_mul d)
  convert h using 1
  field_simp
  ring

private theorem oldLi_major {t K : ℝ} (ht : 0 < t) (hl : 0 < log t) :
    HasDerivAt (fun u : ℝ => K * u / (log u)^6)
      (K * (log t - 6) / (log t)^7) t := by
  have h := ((hasDerivAt_id' t).const_mul K).fun_div
    ((Real.hasDerivAt_log ht.ne').fun_pow 6) (pow_ne_zero 6 hl.ne')
  convert h using 1
  norm_num
  field_simp

private theorem oldLi_integral (a : ℕ → ℝ) (d C K x y : ℝ)
    (hC : 0 < C) (hK : C ≤ K) (hx : 2 ≤ x) (hlog : 7 ≤ log x) (hxy : x ≤ y)
    (h : ∀ t : ℝ, x ≤ t →
      |(∑ n ∈ Icc 0 ⌊t⌋₊, a n) - d * oldLi t| ≤ C * t / (log t)^7)
    (hint : IntegrableOn (deriv log) (Set.Icc x y)) :
    |(∫ t in Set.Ioc x y, deriv log t * ∑ n ∈ Icc 0 ⌊t⌋₊, a n) -
      ((log y * (d * oldLi y) - d * y) - (log x * (d * oldLi x) - d * x))| ≤
      K * y / (log y)^6 - K * x / (log x)^6 := by
  have hx0 : 0 < x := by linarith
  have ht (t : ℝ) (ht : t ∈ Set.Icc x y) := hx.trans ht.1
  have hp (t : ℝ) (ht : t ∈ Set.Icc x y) := hx0.trans_le ht.1
  have hl (t : ℝ) (ht : t ∈ Set.Icc x y) := hlog.trans (Real.log_le_log hx0 ht.1)
  have hc (t : ℝ) (ht : t ∈ Set.Icc x y) : 0 < log t := by linarith only [hl t ht]
  let f := fun t : ℝ => t⁻¹ * (d * oldLi t)
  let g := fun t : ℝ => K * (log t - 6) / (log t)^7
  have cl : ContinuousOn log (Set.Icc x y) :=
    continuousOn_id.log (fun t ht => (hp t ht).ne')
  have cp : ContinuousOn oldLi (Set.Icc x y) :=
    fun t hi => (oldLi_deriv (ht t hi)).continuousAt.continuousWithinAt
  have cf : ContinuousOn f (Set.Icc x y) :=
    (continuousOn_id.inv₀ (fun t ht => (hp t ht).ne')).mul (continuousOn_const.mul cp)
  have cg : ContinuousOn g (Set.Icc x y) :=
    (continuousOn_const.mul (cl.sub continuousOn_const)).div
      (cl.pow 7) (fun t hi => pow_ne_zero 7 (hc t hi).ne')
  have hf : (∫ t in Set.Ioc x y, f t) =
      (log y * (d * oldLi y) - d * y) - (log x * (d * oldLi x) - d * x) := by
    rw [← intervalIntegral.integral_of_le hxy]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ => log u * (d * oldLi u) - d * u) ?_ (cf.intervalIntegrable_of_Icc hxy)
    rw [Set.uIcc_of_le hxy]
    exact fun t hi => oldLi_main (ht t hi)
  have hg : (∫ t in Set.Ioc x y, g t) = K * y / (log y)^6 - K * x / (log x)^6 := by
    rw [← intervalIntegral.integral_of_le hxy]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ => K * u / (log u)^6) ?_ (cg.intervalIntegrable_of_Icc hxy)
    rw [Set.uIcc_of_le hxy]
    exact fun t hi => oldLi_major (hp t hi) (hc t hi)
  have h1 := (integrableOn_mul_sum_Icc a (m := 0) hx0.le hint).mono_set Set.Ioc_subset_Icc_self
  have h2 : IntegrableOn f (Set.Ioc x y) := cf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have h3 : IntegrableOn g (Set.Ioc x y) := cg.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [← hf, ← hg, ← integral_sub h1 h2]
  apply abs_integral_le_integral_abs.trans
  refine setIntegral_mono_on (Integrable.abs (Integrable.sub h1 h2)) h3 measurableSet_Ioc ?_
  intro t hi
  have hit := Set.Ioc_subset_Icc_self hi
  have ht0 := hp t hit
  have hl0 := hc t hit
  unfold f g
  rw [Real.deriv_log, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr ht0)]
  calc
    _ ≤ t⁻¹ * (C * t / (log t)^7) :=
        mul_le_mul_of_nonneg_left (h t hi.1.le) (inv_nonneg.mpr ht0.le)
    _ = C / (log t)^7 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right
      (hK.trans (le_mul_of_one_le_right (hC.le.trans hK) (by linarith only [hl t hit])))
      (by positivity)

private def oldLi_base (a : ℕ → ℝ) (d x : ℝ) : ℝ :=
  (∑ n ∈ range (⌊x⌋₊ + 1), a n * Real.log n) - d * x -
    log x * ((∑ n ∈ Icc 0 ⌊x⌋₊, a n) - d * oldLi x)

private theorem oldLi_bound (a : ℕ → ℝ) (d C K x y : ℝ)
    (hC : 0 < C) (hK : C ≤ K) (hx : 2 ≤ x) (hlog : 7 ≤ log x) (hxy : x ≤ y)
    (h : ∀ t : ℝ, x ≤ t →
      |(∑ n ∈ Icc 0 ⌊t⌋₊, a n) - d * oldLi t| ≤ C * t / (log t)^7)
    (hbase : |oldLi_base a d x| ≤ K * x / (log x)^6) :
    |(∑ n ∈ range (⌊y⌋₊ + 1), a n * log n) - d * y| ≤ (K + C) * y / (log y)^6 := by
  have hx0 : 0 < x := by linarith
  have hly : 0 < log y := by linarith only [hlog, Real.log_le_log hx0 hxy]
  have hint : IntegrableOn (deriv log) (Set.Icc x y) := by
    rw [Real.deriv_log']
    exact (continuousOn_id.inv₀ (fun t hi => (hx0.trans_le hi.1).ne')).integrableOn_Icc
  have hw := oldLi_integral a d C K x y hC hK hx hlog hxy h hint
  have hu : |log y * ((∑ n ∈ Icc 0 ⌊y⌋₊, a n) - d * oldLi y)| ≤ C * y / (log y)^6 := by
    rw [abs_mul, abs_of_pos hly]
    exact (mul_le_mul_of_nonneg_left (h y hxy) hly.le).trans_eq (by field_simp)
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
  unfold oldLi_base at hbase
  rw [add_mul, add_div]
  exact abs_le.mpr ⟨by linarith only [he, (abs_le.mp hw).2, (abs_le.mp hu).1, (abs_le.mp hbase).1],
    by linarith only [he, (abs_le.mp hw).1, (abs_le.mp hu).2, (abs_le.mp hbase).2]⟩

/-- Log weighting as in Windows, Lemma 9.6, for the inverse-log precision
used here. No initial values of the sequence need be controlled.
The threshold and the implied positive constant may depend on the sequence. -/
theorem old_log_weight (a : ℕ → ℝ) (d C : ℝ) (hC : 0 < C)
    (h : ∀ᶠ t : ℝ in atTop, |(∑ n ∈ range (⌊t⌋₊ + 1), a n) -
      d * (∫ u in (2:ℝ)..t, 1 / Real.log u)| ≤ C * t / (Real.log t)^7) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℝ in atTop,
      |(∑ n ∈ range (⌊t⌋₊ + 1), a n * Real.log n) - d * t| ≤ B * t / (Real.log t)^6 := by
  obtain ⟨x,ha,hx,hlog⟩ := ((eventually_forall_ge_atTop.mpr h).and
    ((eventually_ge_atTop (2:ℝ)).and
      (Real.tendsto_log_atTop.eventually (eventually_ge_atTop 7)))).exists
  have hx0 : 0 < x := by linarith
  have hl0 : 0 < log x := by linarith
  let K := max C (|oldLi_base a d x| * (log x)^6 / x)
  have hK : C ≤ K := le_max_left _ _
  have hb : |oldLi_base a d x| ≤ K * x / (log x)^6 :=
    (le_div_iff₀ (by positivity : 0 < (log x)^6)).mpr
      ((div_le_iff₀ hx0).mp (le_max_right _ _))
  refine ⟨K+C, add_pos (hC.trans_le hK) hC, ?_⟩
  filter_upwards [eventually_ge_atTop x] with t ht
  refine oldLi_bound a d C K x t hC hK hx hlog ht ?_ hb
  intro u hu
  have hs : range (⌊u⌋₊ + 1) = Icc 0 ⌊u⌋₊ :=
    Nat.range_eq_Icc_zero_sub_one _ (Nat.succ_ne_zero _)
  rw [← hs]
  exact ha u hu

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.old_log_weight
