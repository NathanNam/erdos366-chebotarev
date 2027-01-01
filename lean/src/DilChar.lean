import DilCharBase
import PlanOrthSum

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

open scoped ComplexConjugate

variable {M : ℕ}

theorem step_zero (χ : DirichletCharacter ℂ M) (d : Pulse M) (s : ℕ → ℝ → Prop)
    (hg : TableStep M grid (tableBit s)) {n : ℕ} {v : ℝ} (hv : 0 < v) (hn : v < (n:ℝ)) :
    stepTerm χ d s n v = 0 := by
  have hn' := hv.trans hn
  have he : gridCoeff χ s (v/n) = 0 := by
    unfold gridCoeff coeff
    rw [sum_eq_zero,zero_div]
    intro b hb
    rw [tableSample,(small_test s hg hb).2 _ (div_pos hv hn') ((div_lt_one hn').mpr hn),
      Nat.cast_zero,Complex.ofReal_zero,mul_zero]
  rw [stepTerm,he,zero_mul,mul_zero]

theorem coeff_mixed (χ : DirichletCharacter ℂ M) (x y : ℕ → ℝ) :
    (conj (coeff χ x) * coeff χ y).re = charAvg χ (fun a b => x a * y b) := by
  have he : conj (coeff χ x) * coeff χ y =
      (∑ a ∈ Ico 1 M, ∑ b ∈ Ico 1 M,
        (conj (χ (a : ZMod M)) * χ (b : ZMod M)) * ((x a * y b : ℝ) : ℂ)) /
          ((((M:ℝ)-1)^2 : ℝ) : ℂ) := by
    rw [coeff,coeff,map_div₀,map_sub,Complex.conj_natCast,map_one,map_sum,
      div_mul_div_comm,Finset.sum_mul_sum,Complex.ofReal_pow,Complex.ofReal_sub,
      Complex.ofReal_natCast,Complex.ofReal_one,sq]
    congr 1
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
    ring
  rw [he,Complex.div_ofReal_re,charAvg,Complex.re_sum]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [Complex.re_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_comm,Complex.re_ofReal_mul,mul_comm]

variable [NeZero M]

/-- The primitive character in the twist retains the Euler factor at M
for the principal character, via the exceptional column of the response. -/
theorem step_sum (hm : M.Prime) (χ : DirichletCharacter ℂ M) (d : Pulse M)
    (s : ℕ → ℝ → Prop) (hg : TableStep M grid (tableBit s)) {v : ℝ} (hv : 1 ≤ v) :
    (∑' n : ℕ, stepTerm χ d s n v) =
      (conj (coeff χ (fun b => labelOsc d b v)) *
        coeff χ (fun b => mangoldtResponse M (tableBit s) b v)) / ((v^2:ℝ):ℂ) := by
  have hv' := zero_lt_one.trans_le hv
  have hf : ∀ n ∉ range (⌊v⌋₊+1), stepTerm χ d s n v = 0 := by
    intro n hn
    apply step_zero χ d s hg hv'
    exact (Nat.floor_lt hv'.le).mp (Nat.lt_of_succ_le (not_lt.mp (mt mem_range.mpr hn)))
  rw [tsum_eq_sum hf,mangoldt_coeff hm,convolution,mul_sum,sum_div]
  apply sum_congr rfl
  intro n _
  simp only [stepTerm,twist,gridCoeff,pulseShift,labelOsc_eq d _ hv,Complex.ofReal_pow]
  ring

theorem centered_char (hm : M.Prime) (d : Pulse M) (s : ℕ → ℝ → Prop)
    (hg : TableStep M grid (tableBit s)) {v : ℝ} (hv : 1 ≤ v) :
    centered d s v = (∑ χ : DirichletCharacter ℂ M, ∑' n : ℕ, stepTerm χ d s n v).re := by
  rw [Complex.re_sum]
  simp_rw [step_sum hm _ d s hg hv,Complex.div_ofReal_re,coeff_mixed]
  rw [← sum_div,charAvg_sum hm,centered,avg,avg,div_right_comm _ ((M:ℝ)-1) (v^2)]
  congr 1
  rw [sum_div]
  apply sum_congr rfl
  intro b _
  unfold oscilland
  ring

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms step_zero
#print axioms coeff_mixed
#print axioms step_sum
#print axioms centered_char
