import PlanMellin
import PlanOrthBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {M : ℕ}

/-- The second wave is translated, with the first character conjugated. -/
theorem mixed_waves (χ : DirichletCharacter ℂ M) (X Y : Profile ℕ) (w t : ℝ) :
    conj (wave χ X w) * wave χ Y (w-t) =
      (∑ a ∈ Ico 1 M, ∑ b ∈ Ico 1 M,
        (conj (χ (a : ZMod M)) * χ (b : ZMod M)) *
          ((axis X a w * axis Y b (w-t) : ℝ) : ℂ)) / ((((M:ℝ)-1)^2 : ℝ) : ℂ) := by
  rw [wave, wave, map_div₀, map_sub, Complex.conj_natCast, map_one, map_sum,
    div_mul_div_comm, Finset.sum_mul_sum, Complex.ofReal_pow, Complex.ofReal_sub,
    Complex.ofReal_natCast, Complex.ofReal_one, sq]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [map_mul, axisC, axisC, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

/-- Pass through both finite sums before taking the real part, using absolute integrability. -/
theorem mix_integral (c : ℕ → ℕ → ℂ) (f : ℕ → ℕ → ℝ → ℝ)
    (h : ∀ a ∈ Ico 1 M, ∀ b ∈ Ico 1 M, Integrable (f a b)) :
    (∫ w : ℝ, ∑ a ∈ Ico 1 M, ∑ b ∈ Ico 1 M, c a b * (f a b w : ℂ)).re =
      ∑ a ∈ Ico 1 M, ∑ b ∈ Ico 1 M, (c a b).re * ∫ w, f a b w := by
  have h₁ : ∀ a ∈ Ico 1 M, ∀ b ∈ Ico 1 M,
      Integrable (fun w => c a b * (f a b w : ℂ)) :=
    fun a ha b hb => (h a ha b hb).ofReal.const_mul _
  have h₂ : ∀ a ∈ Ico 1 M, Integrable (fun w => ∑ b ∈ Ico 1 M, c a b * (f a b w : ℂ)) :=
    fun a ha => integrable_finsetSum _ (h₁ a ha)
  rw [integral_finsetSum _ h₂, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [integral_finsetSum _ (h₁ a ha), Complex.re_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [integral_const_mul, integral_complex_ofReal, mul_comm, Complex.re_ofReal_mul, mul_comm]

theorem mixed_axis (χ : DirichletCharacter ℂ M) (X Y : Profile ℕ) (t : ℝ)
    (h : ∀ a ∈ Ico 1 M, ∀ b ∈ Ico 1 M, Integrable (fun w : ℝ => axis X a w * axis Y b (w-t))) :
    charAvg χ (fun a b => physical X Y a b (Real.exp (-t))) =
      Real.exp (-t/2) * (∫ w, conj (wave χ X w) * wave χ Y (w-t)).re := by
  simp_rw [charAvg, physical_axis, mixed_waves]
  rw [integral_div, Complex.div_ofReal_re,
    mix_integral (fun a b => conj (χ (a : ZMod M)) * χ (b : ZMod M))
      (fun a b w => axis X a w * axis Y b (w-t)) h, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [mul_left_comm]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms mixed_waves
#print axioms mix_integral
#print axioms mixed_axis
