import DilGaussFlip

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ}

open FourierTransform
open scoped RealInnerProductSpace Real
open Complex (I)

def gaussWidth (η : ℝ) := (4*π^2*η)⁻¹ - 1

def gaussBoost (c : ℝ) := ((↑(1+c⁻¹):ℂ))^(1/2:ℂ)

theorem boost_combine {η : ℝ} (hw : 0 < gaussWidth η) :
    ((π:ℂ)/(↑(4*π^2*η:ℝ):ℂ)) ^ (1 / 2 : ℂ) =
    gaussBoost (gaussWidth η) * ((π:ℂ)*↑(gaussWidth η)) ^ (1 / 2 : ℂ) := by
  have he : π/(4*π^2*η) = (1+(gaussWidth η)⁻¹) * (π*gaussWidth η) := by
    rw [add_mul,one_mul,mul_left_comm,inv_mul_cancel₀ hw.ne',mul_one,gaussWidth]
    ring
  rw [gaussBoost,← Complex.ofReal_mul,← Complex.mul_cpow_ofReal_nonneg
    (show 0 ≤ 1+(gaussWidth η)⁻¹ by positivity) (by positivity),
    ← Complex.ofReal_mul,← he,Complex.ofReal_div]

theorem phase_combine {η : ℝ} (he : 0 < η) (b u : ℝ) :
    (η:ℂ)*(b:ℂ)^2 + (-(π:ℂ)^2 * (↑(-2*η*b-u:ℝ):ℂ)^2 / ↑(4*π^2*η:ℝ)) +
      (↑(b*u):ℂ) =
    -(π:ℂ)^2 * ↑(gaussWidth η) * (u:ℂ)^2 + (↑(-π^2*u^2):ℂ) := by
  have hπ := Real.pi_ne_zero
  unfold gaussWidth
  push_cast
  have hη : (η:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he.ne'
  field_simp [hη]
  ring

/-- A fixed Gaussian on the data makes its unweighted logarithmic pullback
integrable even when the original Mellin hypothesis holds only at b. -/
theorem right_soft {b η : ℝ} {B : ℝ → ℂ} (hi : MellinConvergent B (b:ℂ))
    (he : 0 < η) (hw : 0 < gaussWidth η) :
    rightIntegral b B η = gaussBoost (gaussWidth η) *
    ∫ u : ℝ, (((π:ℂ) * ↑(gaussWidth η)) ^ (1/2:ℂ) *
      Complex.exp (-(π:ℂ)^2 * ↑(gaussWidth η) * ‖(0:ℝ)-u‖^2)) • softWave B u := by
  rw [right_fourier_flip hi he,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  have hu : (↑‖(0:ℝ)-u‖:ℂ)^2 = (u:ℂ)^2 := by
    simp only [← Complex.ofReal_pow,Real.norm_eq_abs,zero_sub,abs_neg,sq_abs]
  have h := congrArg Complex.exp (phase_combine he b u)
  simp only [Complex.exp_add] at h
  rw [phase_fourier he,boost_combine hw,rightWave,softWave,smul_eq_mul,smul_eq_mul,hu]
  linear_combination gaussBoost (gaussWidth η) *
    (((π:ℂ) * ↑(gaussWidth η)) ^ (1/2:ℂ)) * B (Real.exp u) * h

theorem gaussWidth_top : Tendsto gaussWidth (𝓝[>] 0) atTop := by
  apply tendsto_atTop_add_const_right _ (-1:ℝ)
  simp_rw [mul_inv_rev]
  exact tendsto_inv_nhdsGT_zero.atTop_mul_const (by positivity)

theorem gaussBoost_one : Tendsto gaussBoost atTop (𝓝 1) := by
  have h : Tendsto (fun c : ℝ => (↑(1+c⁻¹):ℂ)) atTop (𝓝 (1:ℂ)) := by
    simpa using (tendsto_inv_atTop_zero.const_add (1:ℝ)).ofReal
  have hp : ContinuousAt (fun z : ℂ => z^(1/2:ℂ)) 1 :=
    continuousAt_cpow_const (by simp)
  have hh := hp.tendsto.comp h
  simp only [Complex.one_cpow] at hh
  exact hh

theorem gauss_right {b : ℝ} {B : ℝ → ℂ} (hc : ContinuousAt B 1)
    (hi : MellinConvergent B (b:ℂ)) :
    Tendsto (fun η : ℝ => (∫ t : ℝ, Complex.exp (η*((b:ℂ)+(t:ℂ)*I)^2) *
      mellin B ((b:ℂ)+(t:ℂ)*I)) / ((2*π:ℝ):ℂ)) (𝓝[>] 0) (𝓝 (B 1)) := by
  have h := Real.tendsto_integral_gaussian_smul' (soft_int hi) (soft_cont hc)
  rw [show softWave B 0 = B 1 by simp [softWave]] at h
  simp only [Module.finrank_self,Nat.cast_one] at h
  have hl := (gaussBoost_one.mul h).comp gaussWidth_top
  rw [one_mul] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin,gaussWidth_top.eventually (eventually_gt_atTop 0)] with η he hw
  exact (right_soft hi he hw).symm

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms gaussWidth
#print axioms gaussBoost
#print axioms boost_combine
#print axioms phase_combine
#print axioms right_soft
#print axioms gaussWidth_top
#print axioms gaussBoost_one
#print axioms gauss_right
