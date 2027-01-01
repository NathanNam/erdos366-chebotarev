import BandAbel
import BandCesaro
open Filter MeasureTheory Chebyshev Finset
open scoped Topology Interval ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Global366.PulsePNT

def hError (C x : ℝ) := harmonic x - Real.log x - C

theorem h_int {x : ℝ} (hx : 1 ≤ x) :
    IntervalIntegrable harmonic volume 1 x := by
  have hi := integrableOn_mul_sum_Icc (fun n => Λ n / (n:ℝ))
    (m:=0) (a:=1) (b:=x) zero_le_one
    (g:=fun _ => (1:ℝ)) continuousOn_const.integrableOn_Icc
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
  simpa only [one_mul] using! hi

theorem error_int (C x : ℝ) (hx : 1 ≤ x) : IntervalIntegrable (hError C) volume 1 x := by
  exact ((h_int hx).sub intervalIntegral.intervalIntegrable_log').sub intervalIntegrable_const

theorem pnt_error (C x : ℝ) (hx : 1 ≤ x) :
    ψ x / x = hError C x - (∫ t in (1:ℝ)..x, hError C t) / x + 1 + (C-1)/x := by
  have hp : 0 < x := zero_lt_one.trans_le hx
  have hl : IntervalIntegrable (fun t => harmonic t - Real.log t) volume 1 x :=
    (h_int hx).sub intervalIntegral.intervalIntegrable_log'
  rw [psi_by_harmonic hx]
  unfold hError
  rw [intervalIntegral.integral_sub hl intervalIntegrable_const,
    intervalIntegral.integral_sub (h_int hx) intervalIntegral.intervalIntegrable_log',
    integral_log,intervalIntegral.integral_const,smul_eq_mul,Real.log_one]
  field_simp
  ring

theorem pnt_of_harmonic {C : ℝ} (h : Tendsto (fun x => harmonic x - Real.log x) atTop (𝓝 C)) :
    PNT := by
  have he : Tendsto (hError C) atTop (𝓝 0) := by
    simpa only [sub_self] using! h.sub_const C
  have ha := mean_zero (error_int C) he
  have hr : Tendsto (fun x : ℝ => (C-1)/x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have ht := ((he.sub ha).add_const 1).add hr
  rw [sub_zero,zero_add,add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  exact (pnt_error C x hx).symm

theorem harmonic_iff {C : ℝ} :
    Tendsto (fun x => harmonic x - Real.log x) atTop (𝓝 C) ↔
    Tendsto J atTop (𝓝 (C-1)) := by
  constructor
  · intro h
    apply (h.sub (show Tendsto (fun x : ℝ => ψ x/x) atTop (𝓝 1) from pnt_of_harmonic h)).congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    rw [harmonic_by_psi hx,add_sub_cancel_left]
  · intro h
    have hp : Tendsto (fun x : ℝ => ψ x/x) atTop (𝓝 1) := newman h
    have hl := hp.add h
    rw [show 1 + (C-1) = C by ring] at hl
    apply hl.congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    exact (harmonic_by_psi hx).symm

end Global366.PulsePNT
end
open Global366.PulsePNT
#print axioms h_int
#print axioms error_int
#print axioms pnt_error
#print axioms pnt_of_harmonic
#print axioms harmonic_iff
