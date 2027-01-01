import N57Swap
import Mathlib.LinearAlgebra.Matrix.Trace
namespace Erdos366.Noise
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix
variable {ι n : Type} [DecidableEq ι] [Fintype ι] [Fintype n] [DecidableEq n]

theorem trace_first (i : ι) : mean (fun x : ι → Fin 4 => fourth (x i)) = 0 := by
  rw [resample i]
  simp only [Function.update_self,mean_const, fourth_moments.first, Complex.ofReal_zero]

theorem trace_cross (i j : ι) : mean (fun x : ι → Fin 4 => fourth (x i) * fourth (x j)) = 0 := by
  rw [resample i]
  by_cases h : j = i
  · subst j
    simp only [Function.update_self,mean_const,fourth_moments.second,Complex.ofReal_zero]
  simp only [Function.update_self,Function.update_of_ne h,mean_scale,trace_first,mul_zero,mean_const]

theorem trace_cov (i j : ι) :
    mean (fun x : ι → Fin 4 => star (fourth (x i)) * fourth (x j)) = if i = j then 1 else 0 := by
  rw [resample i]
  by_cases h : j = i
  · subst j
    simp only [Function.update_self,mean_const,Complex.star_def,Complex.conj_mul',
      fourth_moments.unit, Complex.ofReal_one,one_pow,ite_true]
  simp only [Function.update_self,Function.update_of_ne h,mean_scale,trace_first,
    mul_zero,mean_const, ite_eq_right (Ne.symm h)]

theorem trace_cross_shift (i j : ι) (a b : ℂ) :
    mean (fun x : ι → Fin 4 => (a + fourth (x i)) * (b + fourth (x j))) = a * b := by
  have he (x : ι → Fin 4) : (a + fourth (x i)) * (b + fourth (x j)) =
      a * b + a * fourth (x j) + b * fourth (x i) + fourth (x i) * fourth (x j) := by ring
  simp only [he,mean_add, mean_const, mean_scale,trace_first, trace_cross, mul_zero,add_zero]

theorem trace_cov_shift (i j : ι) (a b : ℂ) :
    mean (fun x : ι → Fin 4 => star (a + fourth (x i)) * (b + fourth (x j))) =
      star a * b + if i = j then 1 else 0 := by
  have he (x : ι → Fin 4) : star (a + fourth (x i)) * (b + fourth (x j)) =
      star a * b + star a * fourth (x j) + b * star (fourth (x i)) +
        star (fourth (x i)) * fourth (x j) := by
    rw [star_add]
    ring
  simp only [he,mean_add,mean_const,mean_scale,mean_star,trace_first,trace_cov,
    star_zero,mul_zero,add_zero]

end
end Erdos366.Noise
