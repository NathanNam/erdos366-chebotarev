import DilGaussWave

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

def phase (b η : ℝ) (w : ℝ) :=
  Complex.exp (-(↑(4*π^2*η:ℝ):ℂ) * ‖w‖ ^ 2 + 2 * π * I * ⟪-2*η*b,w⟫)

def rightIntegral (b : ℝ) (B : ℝ → ℂ) (η : ℝ) :=
  (∫ t : ℝ, Complex.exp (η*((b:ℂ)+(t:ℂ)*I)^2) *
    mellin B ((b:ℂ)+(t:ℂ)*I)) / ((2*π:ℝ):ℂ)

theorem phase_exp (b η w : ℝ) :
    Complex.exp (η*((b:ℂ)+(↑(-(2*π)*w:ℝ))*I)^2) =
      Complex.exp (η*(b:ℂ)^2) * phase b η w := by
  rw [phase,← Complex.exp_add,Real.inner_apply,Real.norm_eq_abs]
  congr 1
  simp only [← Complex.ofReal_pow, sq_abs]
  push_cast
  linear_combination (↑η * 4 * (↑π:ℂ)^2 * (↑w:ℂ)^2) * Complex.I_sq

theorem right_fourier_flip {b η : ℝ} {B : ℝ → ℂ} (hi : MellinConvergent B (b:ℂ))
    (he : 0 < η) :
    rightIntegral b B η =
    Complex.exp (η*(b:ℂ)^2) * ∫ u : ℝ, 𝓕 (phase b η) u • rightWave b B u := by
  have hp : 0 < (↑(4*π^2*η:ℝ):ℂ).re := by rw [Complex.ofReal_re]; positivity
  have hg : Integrable (phase b η) :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hp _ _
  have hf : (∫ w, phase b η w • 𝓕 (rightWave b B) w) =
      ∫ u, 𝓕 (phase b η) u • rightWave b B u := by
    simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner hg (right_int hi)).symm
  rw [← hf,← integral_const_mul]
  let q := fun t : ℝ => Complex.exp (η*((b:ℂ)+(t:ℂ)*I)^2) * mellin B ((b:ℂ)+(t:ℂ)*I)
  trans ∫ w : ℝ, q (-(2*π)*w)
  · rw [Measure.integral_comp_mul_left,abs_inv,abs_neg,abs_of_pos (by positivity : 0 < 2*π),
      Complex.real_smul,Complex.ofReal_inv,← div_eq_inv_mul]
    rfl
  · apply integral_congr_ae
    filter_upwards with w
    unfold q
    rw [phase_exp,right_fourier,smul_eq_mul,mul_assoc]

theorem phase_fourier {b η : ℝ} (he : 0 < η) (u : ℝ) :
    𝓕 (phase b η) u =
      ((π:ℂ)/(↑(4*π^2*η:ℝ):ℂ)) ^ (1 / 2 : ℂ) *
      Complex.exp (-(π:ℂ)^2 * (↑(-2*η*b-u:ℝ):ℂ)^2 / ↑(4*π^2*η:ℝ)) := by
  have hp : 0 < (↑(4*π^2*η:ℝ):ℂ).re := by rw [Complex.ofReal_re]; positivity
  unfold phase
  rw [fourier_gaussian_innerProductSpace' hp,Module.finrank_self, Nat.cast_one,
    Real.norm_eq_abs]
  simp only [← Complex.ofReal_pow,sq_abs]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms phase
#print axioms rightIntegral
#print axioms phase_exp
#print axioms right_fourier_flip
#print axioms phase_fourier
