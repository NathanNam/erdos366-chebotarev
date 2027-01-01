import AbelBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

theorem LogMean.scale {f : ℝ → ℝ} {K a : ℝ} (h : LogMean f K)
    (ha : 0 < a) (ha' : a ≤ 1)
    (hi : ∀ x : ℝ, a ≤ x → IntervalIntegrable f volume a x) :
    LogMean (fun t => f (a*t)) K := by
  have hm (x : ℝ) (hx : 1 ≤ x) : a ≤ a*x := le_mul_of_one_le_right ha.le hx
  constructor
  · intro x hx
    simpa only [div_self ha.ne',mul_div_cancel_left₀ _ ha.ne'] using
      (hi _ (hm x hx)).comp_mul_left (c:=a)
  obtain ⟨C,hC,hb⟩ := h.bound
  let L := ∫ t in a..(1:ℝ), |f t-K|
  have hL : 0 ≤ L := intervalIntegral.integral_nonneg ha' (fun t _ => abs_nonneg _)
  refine ⟨a⁻¹*(L+C),by positivity,fun x hx => ?_⟩
  change |∫ t in (1:ℝ)..x, (fun t => f t - K) (a*t)| ≤ _
  rw [intervalIntegral.integral_comp_mul_left (fun t => f t-K) ha.ne',
    smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr ha),mul_one,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr ha).le
  have hx' := Real.log_nonneg hx
  have hL' : L ≤ L*(1+Real.log x) := by nlinarith
  rw [add_mul]
  rcases le_total (a*x) 1 with ht|ht
  · refine (intervalIntegral.abs_integral_le_integral_abs (hm x hx)).trans ?_
    have hh : IntervalIntegrable (fun t => |f t-K|) volume a 1 :=
      ((hi 1 ha').sub intervalIntegrable_const).abs
    have hh' := intervalIntegral.integral_mono_interval le_rfl (hm x hx) ht
      (Eventually.of_forall fun _ => abs_nonneg _) hh
    exact hh'.trans (hL'.trans (le_add_of_nonneg_right (by positivity)))
  · rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hi 1 ha').sub intervalIntegrable_const) ((h.int _ ht).sub intervalIntegrable_const)]
    have hlog := Real.log_le_log (mul_pos ha (zero_lt_one.trans_le hx))
      (mul_le_of_le_one_left (zero_le_one.trans hx) ha')
    exact (abs_add_le _ _).trans (add_le_add
      ((intervalIntegral.abs_integral_le_integral_abs ha').trans hL')
      ((hb _ ht).trans (mul_le_mul_of_nonneg_left (by linarith) hC)))

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms LogMean.scale
