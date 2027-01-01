import AbelBase
import TailLog

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

theorem log_shifted_exact {M j : ℕ} (hm : 0 < (M:ℝ)) (a : ℝ)
    (hcount : ∀ u : ℝ, 0 ≤ u → tally M j 0 ⌊u⌋₊ = (⌊u/M+a⌋ : ℤ))
    {x : ℝ} (hx : 1 ≤ x) :
    logError M j x = sawError (M:ℝ)⁻¹ a x + 1/(M:ℝ) := by
  let c (n : ℕ) : ℝ := if n = 0 then 0 else if n % M = j then 1 else 0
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
  have hS (u : ℝ) (hu : 0 ≤ u) :
      saw ((M:ℝ)⁻¹*u+a) = u/M + (a-1/2) - N u := by
    rw [hN u hu,inv_mul_eq_div,saw,Int.fract]
    ring
  have hci : ContinuousOn (fun u : ℝ => u⁻¹) (Set.Icc 1 x) :=
    continuousOn_id.inv₀ fun _ hu => (zero_lt_one.trans_le hu.1).ne'
  have hi : IntervalIntegrable (fun u : ℝ => u⁻¹) volume 1 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr hci.integrableOn_Icc
  have hiN : IntervalIntegrable (fun u => u⁻¹ * N u) volume 1 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
      (integrableOn_mul_sum_Icc c zero_le_one hci.integrableOn_Icc)
  have hlog : logSegment M j 0 ⌊x⌋₊ =
      Real.log x * N x - ∫ u in (1:ℝ)..x, u⁻¹ * N u := by
    have hh := sum_mul_eq_sub_integral_mul₀ (f := Real.log) c hc x
      (fun _ hu => Real.differentiableAt_log (zero_lt_one.trans_le hu.1).ne')
      (by rw [Real.deriv_log']; exact hci.integrableOn_Icc)
    rw [hsum,Real.deriv_log',← intervalIntegral.integral_of_le hx] at hh
    exact hh
  have hpiece : (∫ u in (1:ℝ)..x, u⁻¹ * saw ((M:ℝ)⁻¹*u+a)) =
      ∫ u in (1:ℝ)..x, (1/(M:ℝ) + u⁻¹*(a-1/2)) - u⁻¹*N u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hx] at hu
    have hu' := zero_lt_one.trans_le hu.1
    dsimp only
    rw [hS u hu'.le]
    field_simp
  have hx' := zero_lt_one.trans_le hx
  rw [logError,sawError,hlog,hS x hx'.le,hpiece,
    intervalIntegral.integral_sub (intervalIntegrable_const.add (hi.mul_const _)) hiN,
    intervalIntegral.integral_add intervalIntegrable_const (hi.mul_const _),
    intervalIntegral.integral_const, smul_eq_mul,intervalIntegral.integral_mul_const,
    integral_inv_of_pos zero_lt_one hx',div_one]
  ring

theorem log_error_eq {M j : ℕ} (hj : 0 < j) (hm : j < M) {x : ℝ} (hx : 1 ≤ x) :
    logError M j x = sawError (M:ℝ)⁻¹ (1-(j:ℝ)/M) x + 1/(M:ℝ) :=
  log_shifted_exact (by exact_mod_cast hj.trans hm) _ (fun _ hu => prefix_tally hj hm hu) hx

theorem log_one_eq {x : ℝ} (hx : 1 ≤ x) : logError 1 0 x = sawError 1 0 x + 1 := by
  have hcount (u : ℝ) (hu : 0 ≤ u) :
      tally 1 0 0 ⌊u⌋₊ = (⌊u/(↑(1:ℕ):ℝ) + 0⌋ : ℤ) := by
    simp [tally,segment,Nat.mod_one,natCast_floor_eq_intCast_floor hu]
  simpa using log_shifted_exact (by simp) 0 hcount hx

theorem log_one_fact (n : ℕ) : logSegment 1 0 0 n = Real.log (Nat.factorial n) := by
  have hs (m : ℕ) : segment 1 0 0 m = Ioc 0 m := by simp [segment,Nat.mod_one]
  simp only [logSegment,hs]
  induction n with
  | zero => simp
  | succ n ih =>
    have hh : Ioc 0 (n+1) = insert (n+1) (Ioc 0 n) := by
      ext k
      simp only [mem_Ioc,mem_insert]
      omega
    rw [hh,sum_insert (by simp),ih,Nat.factorial_succ,Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]

theorem log_error_int (M j : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (logError M j) volume a b := by
  have hm : Monotone (fun t : ℝ => logSegment M j 0 ⌊t⌋₊) := by
    intro u v huv
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      obtain ⟨hk,he⟩ := mem_filter.mp hk
      obtain ⟨hl,hr⟩ := mem_Ioc.mp hk
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hr.trans (Nat.floor_mono huv)⟩,he⟩
    · intro k hk _
      have hp : 1 ≤ k := (mem_Ioc.mp (mem_filter.mp hk).1).1
      exact Real.log_nonneg (by exact_mod_cast hp)
  have hl : ContinuousOn Real.log (Set.Icc a b) :=
    Real.continuousOn_log.mono (fun _ h => (ha.trans_le h.1).ne')
  have hg : ContinuousOn (fun t : ℝ => (t*Real.log t-t)/M) (Set.Icc a b) :=
    ((continuousOn_id.mul hl).sub continuousOn_id).div_const _
  exact hm.intervalIntegrable.sub
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hg.integrableOn_Icc)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms log_shifted_exact
#print axioms log_error_eq
#print axioms log_one_eq
#print axioms log_one_fact
#print axioms log_error_int
