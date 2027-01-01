import PlanTranslate
import PlanMix
import PlanForm

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch FourierTransform
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ} {X Y : Profile ℕ}

def profileAt (χ : DirichletCharacter ℂ M) (X Y : Profile ℕ) (t : ℝ) :=
  charAvg χ (fun a b => physical X Y a b (Real.exp (-t)))

theorem wave_pair (hx : Ready M X) (hy : Ready M Y) (χ : DirichletCharacter ℂ M) (t : ℝ) :
    Integrable (shiftPair (componentMellin χ X) (componentMellin χ Y) t) ∧
    profileAt χ X Y t = Real.exp (-t/2) *
      (∫ ξ, (shiftPair (componentMellin χ X) (componentMellin χ Y) t ξ).re) := by
  have h := translate (hx.waves χ) (hy.waves χ)
    (mellin_fourier χ X) (mellin_fourier χ Y) t
  refine ⟨h.1, ?_⟩
  rw [profileAt,mixed_axis χ X Y t (hx.cross hy t),h.2]
  exact congrArg (Real.exp (-t/2) * ·) (integral_re h.1).symm

theorem weight_eq (χ : DirichletCharacter ℂ M) (X Y : Profile ℕ) (ξ : ℝ) :
    componentWeight χ X Y ξ =
    (shiftPair (componentMellin χ X) (componentMellin χ Y) 0 ξ).re := by
  simp only [componentWeight,shiftPair,phase,zero_mul,neg_zero,Complex.ofReal_zero,
    Complex.exp_zero,one_mul,Complex.div_ofReal_re,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem weight_integrable (hx : Ready M X) (hy : Ready M Y) (χ : DirichletCharacter ℂ M) :
    Integrable (componentWeight χ X Y) := by
  rw [funext (weight_eq χ X Y)]
  exact (wave_pair hx hy χ 0).1.re

theorem mass_integral (hx : Ready M X) (hy : Ready M Y) (χ : DirichletCharacter ℂ M) :
    massAt χ X Y = ∫ ξ, componentWeight χ X Y ξ := by
  have h := (wave_pair hx hy χ 0).2
  simp only [profileAt,neg_zero,zero_div, Real.exp_zero,one_mul] at h
  simp_rw [massAt,h,weight_eq]

theorem mass_swap (χ : DirichletCharacter ℂ M) (hx : Ready M X) (hy : Ready M Y) :
    massAt χ Y X = massAt χ X Y := by
  rw [mass_integral hy hx,mass_integral hx hy]
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [componentWeight,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem weight_diag (χ : DirichletCharacter ℂ M) (X : Profile ℕ) (ξ : ℝ) :
    componentWeight χ X X ξ = ‖componentMellin χ X ξ‖^2 / (2*Real.pi) := by
  rw [componentWeight,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem weight_bound (χ : DirichletCharacter ℂ M) (X Y : Profile ℕ) (ξ : ℝ) :
    |componentWeight χ X Y ξ| ≤ |componentWeight χ X X ξ| + |componentWeight χ Y Y ξ| := by
  rw [weight_diag,weight_diag, componentWeight, abs_div, abs_div, abs_div, ← add_div,
    abs_of_nonneg (sq_nonneg ‖componentMellin χ X ξ‖),abs_of_nonneg (sq_nonneg ‖componentMellin χ Y ξ‖)]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,Complex.norm_conj]
  nlinarith [sq_nonneg (‖componentMellin χ X ξ‖ - ‖componentMellin χ Y ξ‖),
    sq_nonneg ‖componentMellin χ X ξ‖,sq_nonneg ‖componentMellin χ Y ξ‖]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms profileAt
#print axioms wave_pair
#print axioms weight_eq
#print axioms weight_integrable
#print axioms mass_integral
#print axioms mass_swap
#print axioms weight_diag
#print axioms weight_bound
