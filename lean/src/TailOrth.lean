import TailAxisBase
import PlanOrthSum

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

variable {M : ℕ}

/-- Expand one mixed product before summing over characters. -/
theorem err_mixed (χ : DirichletCharacter ℂ M) (d e : Pulse M) (w : ℝ) :
    (conj (wave χ (fullPulse e) w) * errWave χ d w).re =
      charAvg χ (fun a b => Corr.axis (fullPulse e) a w * errAxis d b w) := by
  have he : conj (wave χ (fullPulse e) w) * errWave χ d w =
      (∑ a ∈ Ico 1 M, ∑ b ∈ Ico 1 M,
        (conj (χ (a : ZMod M)) * χ (b : ZMod M)) *
          ((Corr.axis (fullPulse e) a w * errAxis d b w : ℝ) : ℂ)) / ((((M:ℝ)-1)^2 : ℝ) : ℂ) := by
    rw [wave, errWave, map_div₀, map_sub, Complex.conj_natCast, map_one, map_sum,
      div_mul_div_comm, Finset.sum_mul_sum, Complex.ofReal_pow, Complex.ofReal_sub,
      Complex.ofReal_natCast, Complex.ofReal_one, sq]
    congr 1
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [map_mul, axisC, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  rw [he,Complex.div_ofReal_re,charAvg,Complex.re_sum]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [Complex.re_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_comm,Complex.re_ofReal_mul,mul_comm]

variable [NeZero M]

/-- Orthogonality selects equal active labels. The two axis weights give exp(-w). -/
theorem orth_pair (hm : M.Prime) (d e : Pulse M) (w : ℝ) :
    (∑ χ : DirichletCharacter ℂ M, (conj (wave χ (fullPulse e) w) * errWave χ d w).re) =
      Real.exp w * (pairWith M (fullPulse e) (remainder d) (Real.exp w) / (Real.exp w)^2) := by
  simp_rw [err_mixed]
  rw [charAvg_sum hm]
  have he (a : ℕ) : Corr.axis (fullPulse e) a w * errAxis d a w =
      (Real.exp w)⁻¹ * ((fullPulse e a (Real.exp w):ℝ) * remainder d a (Real.exp w)) := by
    rw [Corr.axis,errAxis,mul_mul_mul_comm,← Real.exp_add,show -w/2 + -w/2 = -w by ring,
      Real.exp_neg]
  simp_rw [he]
  rw [avg_mul_left,pairWith]
  have hp := Real.exp_pos w
  field_simp

theorem orth_kernel (hm : M.Prime) (d e : Pulse M) (w : ℝ) :
    (∑ χ : DirichletCharacter ℂ M,
      ((conj (wave χ (fullPulse e) w) * errWave χ d w).re +
       (conj (wave χ (fullPulse d) w) * errWave χ e w).re) / 2) =
      Real.exp w * centeredPair d e (Real.exp w) := by
  rw [← sum_div,sum_add_distrib,orth_pair hm,orth_pair hm,centeredPair]
  ring

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms err_mixed
#print axioms orth_pair
#print axioms orth_kernel
