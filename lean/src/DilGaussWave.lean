import DilBase
import Mathlib.Analysis.Fourier.Inversion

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

def rightWave (b : ℝ) (B : ℝ → ℂ) (u : ℝ) :=
  Complex.exp (↑(b*u)) * B (Real.exp u)

def softWave (B : ℝ → ℂ) (u : ℝ) :=
  Complex.exp (↑(-π^2*u^2)) * B (Real.exp u)

theorem right_log (B : ℝ → ℂ) (b u : ℝ) :
    Real.exp u • (((Real.exp u : ℂ)^((b:ℂ)-1)) • B (Real.exp u)) = rightWave b B u := by
  rw [Complex.real_smul,smul_eq_mul,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero u)),
    ← Complex.ofReal_log (Real.exp_pos u).le,Real.log_exp,Complex.ofReal_exp,
    ← mul_assoc,← Complex.exp_add,rightWave]
  push_cast
  ring_nf

theorem right_int {B : ℝ → ℂ} {b : ℝ} (hi : MellinConvergent B (b:ℂ)) :
    Integrable (rightWave b B) := by
  rw [MellinConvergent,← integrable_comp_exp] at hi
  simp_rw [right_log] at hi
  exact hi

theorem right_fourier (B : ℝ → ℂ) (b w : ℝ) :
    mellin B ((b:ℂ)+(↑(-(2*π)*w:ℝ))*I) = 𝓕 (rightWave b B) w := by
  rw [mellin,← integral_comp_exp, Real.fourier_eq]
  apply integral_congr_ae
  filter_upwards with u
  rw [Complex.real_smul,smul_eq_mul,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero u)),
    ← Complex.ofReal_log (Real.exp_pos u).le,Real.log_exp,Complex.ofReal_exp,
    Circle.smul_def,smul_eq_mul,rightWave,Real.fourierChar_apply,Real.inner_apply,
    ← mul_assoc,← mul_assoc,← Complex.exp_add,← Complex.exp_add]
  push_cast
  ring_nf

theorem soft_int {B : ℝ → ℂ} {b : ℝ} (hi : MellinConvergent B (b:ℂ)) :
    Integrable (softWave B) := by
  have hp : 1 ≤ π^2 := one_le_pow₀ (by linarith [Real.pi_gt_three])
  have hg : Integrable (fun u : ℝ => Complex.exp (↑(-π^2*u^2-b*u)) * rightWave b B u) := by
    refine Integrable.bdd_mul (right_int hi) (by fun_prop) (c:=Real.exp (b^2)) ?_
    filter_upwards with u
    rw [Complex.norm_exp,Complex.ofReal_re,Real.exp_le_exp]
    nlinarith [sq_nonneg (u+b/2),mul_le_mul_of_nonneg_right hp (sq_nonneg u)]
  apply hg.congr
  filter_upwards with u
  rw [rightWave,← mul_assoc,← Complex.exp_add,← Complex.ofReal_add,sub_add_cancel,softWave]

theorem soft_cont {B : ℝ → ℂ} (hc : ContinuousAt B 1) :
    ContinuousAt (softWave B) 0 := by
  have hh : ContinuousAt B (Real.exp 0) := by simpa
  exact ContinuousAt.mul (by fun_prop) (hh.comp Real.continuous_exp.continuousAt)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms rightWave
#print axioms softWave
#print axioms right_log
#print axioms right_int
#print axioms right_fourier
#print axioms soft_int
#print axioms soft_cont
