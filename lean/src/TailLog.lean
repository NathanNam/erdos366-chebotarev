import ProgEnd
import Mathlib.NumberTheory.AbelSummation

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Finset Filter MeasureTheory
open scoped Classical Topology Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- Abel summation with an exact shifted-floor count. Subtract the discrepancy
at the moving endpoint from that at the final endpoint before taking norms. -/
theorem log_shifted {M j : ℕ} (hm : 0 < (M : ℝ)) (a : ℝ)
    (hcount : ∀ u : ℝ, 0 ≤ u → tally M j 0 ⌊u⌋₊ = (⌊u/M + a⌋ : ℤ))
    {t v : ℝ} (ht : 0 < t) (hv : 1 ≤ v) (htv : t ≤ v) :
    |logSegment M j 0 ⌊t⌋₊ - (t * Real.log t - t) / M| ≤ Real.log v + 1/(M:ℝ) := by
  rcases le_or_gt 1 t with ht1|ht1
  · let c (n : ℕ) : ℝ := if n = 0 then 0 else if n % M = j then 1 else 0
    have hc : c 0 = 0 := by simp [c]
    have hsum (n : ℕ) (g : ℕ → ℝ) :
        ∑ k ∈ Icc 0 n, g k * c k = ∑ k ∈ segment M j 0 n, g k := by
      rw [Icc_eq_cons_Ioc (Nat.zero_le n),sum_cons,hc,mul_zero,zero_add,segment,sum_filter]
      refine sum_congr rfl fun k hk => ?_
      simp [c,(mem_Ioc.mp hk).1.ne',mul_ite]
    let N (u : ℝ) := ∑ k ∈ Icc 0 ⌊u⌋₊, c k
    have hN (u : ℝ) (hu : 0 ≤ u) : N u = (⌊u/M + a⌋ : ℤ) := by
      rw [← hcount u hu]
      simpa only [one_mul,sum_const,nsmul_eq_mul,mul_one,tally,N] using
        hsum ⌊u⌋₊ (fun _ => 1)
    have hΔ (u : ℝ) (hu : 0 ≤ u) : |N t - t/M - N u + u/M| ≤ 1 := by
      rw [hN u hu,hN t ht.le,abs_le]
      constructor <;> linarith [Int.floor_le (t/M+a),Int.lt_floor_add_one (t/M+a),
        Int.floor_le (u/M+a),Int.lt_floor_add_one (u/M+a)]
    have hci : ContinuousOn (fun u : ℝ => u⁻¹) (Set.Icc 1 t) :=
      continuousOn_id.inv₀ fun _ hu => (zero_lt_one.trans_le hu.1).ne'
    have hi : IntervalIntegrable (fun u : ℝ => u⁻¹) volume 1 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht1).mpr hci.integrableOn_Icc
    have hiN : IntervalIntegrable (fun u => u⁻¹ * N u) volume 1 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht1).mpr
        (integrableOn_mul_sum_Icc c zero_le_one hci.integrableOn_Icc)
    have hlog : logSegment M j 0 ⌊t⌋₊ =
        Real.log t * N t - ∫ u in (1:ℝ)..t, u⁻¹ * N u := by
      have hh := sum_mul_eq_sub_integral_mul₀ (f := Real.log) c hc t
        (fun _ hu => Real.differentiableAt_log (zero_lt_one.trans_le hu.1).ne')
        (by rw [Real.deriv_log']; exact hci.integrableOn_Icc)
      rw [hsum,Real.deriv_log',← intervalIntegral.integral_of_le ht1] at hh
      exact hh
    let K (u : ℝ) := u⁻¹ * (N t - t/M) - u⁻¹ * N u + 1/(M:ℝ)
    have hK : ‖∫ u in (1:ℝ)..t, K u‖ ≤ ∫ u in (1:ℝ)..t, u⁻¹ := by
      refine intervalIntegral.norm_integral_le_of_norm_le ht1
        (Eventually.of_forall fun u hu => ?_) hi
      have hu0 := zero_lt_one.trans hu.1
      have he : K u = u⁻¹ * (N t - t/M - N u + u/M) := by
        unfold K
        field_simp
      rw [he,Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr hu0)]
      exact mul_le_of_le_one_right (inv_pos.mpr hu0).le (hΔ u hu0.le)
    have he : (∫ u in (1:ℝ)..t, K u) =
        logSegment M j 0 ⌊t⌋₊ - (t * Real.log t - t)/M - 1/(M:ℝ) := by
      unfold K
      rw [intervalIntegral.integral_add ((hi.mul_const _).sub hiN) intervalIntegrable_const,
        intervalIntegral.integral_sub (hi.mul_const _) hiN,intervalIntegral.integral_mul_const,
        integral_inv_of_pos zero_lt_one ht,div_one,intervalIntegral.integral_const,
        smul_eq_mul,hlog]
      ring
    rw [he,Real.norm_eq_abs,integral_inv_of_pos zero_lt_one ht,div_one,abs_le] at hK
    rw [abs_le]
    have htv' := Real.log_le_log ht htv
    have hp : 0 ≤ 1/(M:ℝ) := by positivity
    constructor <;> linarith
  · have hs : logSegment M j 0 ⌊t⌋₊ = 0 := by
      simp [Nat.floor_eq_zero.mpr ht1,logSegment,segment]
    have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
    rw [Real.log_inv] at hi
    have hl := mul_le_mul_of_nonneg_left hi ht.le
    rw [mul_sub,mul_inv_cancel₀ ht.ne'] at hl
    have hr := mul_nonpos_of_nonneg_of_nonpos ht.le (Real.log_nonpos ht.le ht1.le)
    rw [hs,zero_sub,abs_neg,abs_div,abs_of_pos hm,abs_of_nonpos (by linarith : t * Real.log t - t ≤ 0)]
    exact (div_le_div_of_nonneg_right (by linarith : -(t * Real.log t - t) ≤ 1) hm.le).trans
      (le_add_of_nonneg_left (Real.log_nonneg hv))

theorem log_prefix {M j : ℕ} (hj : 0 < j) (hjM : j < M)
    {t v : ℝ} (ht : 0 < t) (hv : 1 ≤ v) (htv : t ≤ v) :
    |logSegment M j 0 ⌊t⌋₊ - (t * Real.log t - t) / M| ≤ Real.log v + 1/(M:ℝ) :=
  log_shifted (by exact_mod_cast hj.trans hjM) (1 - (j:ℝ)/M)
    (fun _ hu => prefix_tally hj hjM hu) ht hv htv

/-- All positive integers form the residue-zero class modulo one. -/
theorem log_factorial {t v : ℝ} (ht : 0 < t) (hv : 1 ≤ v) (htv : t ≤ v) :
    |Real.log (Nat.factorial ⌊t⌋₊) - (t * Real.log t - t)| ≤ Real.log v + 1 := by
  have hs (n : ℕ) : segment 1 0 0 n = Ioc 0 n := by simp [segment, Nat.mod_one]
  have hcount (u : ℝ) (hu : 0 ≤ u) :
      tally 1 0 0 ⌊u⌋₊ = (⌊u/(↑(1:ℕ):ℝ) + 0⌋ : ℤ) := by
    rw [tally, hs, Nat.card_Ioc, Nat.sub_zero, natCast_floor_eq_intCast_floor hu,
      Nat.cast_one, div_one, add_zero]
  have hfact (n : ℕ) : logSegment 1 0 0 n = Real.log (Nat.factorial n) := by
    simp only [logSegment,hs]
    induction n with
    | zero => simp
    | succ n ih =>
      have hh : Ioc 0 (n+1) = insert (n+1) (Ioc 0 n) := by
        ext k
        simp only [mem_Ioc, mem_insert]
        omega
      rw [hh, sum_insert (by simp), ih, Nat.factorial_succ, Nat.cast_mul,
        Real.log_mul (by positivity) (by positivity)]
  have he := log_shifted (by simp) 0 hcount ht hv htv
  rwa [hfact,Nat.cast_one,div_one,div_one] at he

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms log_shifted
#print axioms log_prefix
#print axioms log_factorial
