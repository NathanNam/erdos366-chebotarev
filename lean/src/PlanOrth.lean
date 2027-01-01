import PlanOrthSign

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch FourierTransform
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {M : ℕ}

theorem charAvg_one (hm : M.Prime) (p : ℕ → ℕ → ℝ) :
    charAvg (1 : DirichletCharacter ℂ M) p = avg M (fun a => avg M (fun b => p a b)) := by
  unfold charAvg avg
  rw [← sum_div, div_div, sq]
  congr 1
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  rw [MulChar.one_apply (char_unit hm ha), MulChar.one_apply (char_unit hm hb),
    map_one, mul_one, Complex.one_re, one_mul]

variable [NeZero M]

theorem char_conductor_prime (hm : M.Prime) (χ : DirichletCharacter ℂ M) (h : χ ≠ 1) :
    χ.conductor = M := by
  rcases (Nat.dvd_prime hm).mp χ.conductor_dvd_level with hc|hc
  · exact False.elim (h (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hc))
  · exact hc

theorem charAvg_conductor (hm : M.Prime) (p : ℕ → ℕ → ℝ) :
    (∑ χ : DirichletCharacter ℂ M, Real.log χ.conductor * charAvg χ p) =
      Real.log M * (avg M (fun a => p a a) - avg M (fun a => avg M (fun b => p a b))) := by
  have hχ (χ : DirichletCharacter ℂ M) :
      Real.log χ.conductor * charAvg χ p =
        Real.log M * (charAvg χ p - if χ = 1 then charAvg (1 : DirichletCharacter ℂ M) p else 0) := by
    by_cases h : χ = 1
    · rw [h, DirichletCharacter.conductor_one]
      simp
    · rw [char_conductor_prime hm χ h, ite_eq_right h, sub_zero]
  simp_rw [hχ]
  rw [← mul_sum, sum_sub_distrib, charAvg_sum hm, sum_ite_eq', ite_eq_left (mem_univ _), charAvg_one hm]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms charAvg_one
#print axioms char_conductor_prime
#print axioms charAvg_conductor
