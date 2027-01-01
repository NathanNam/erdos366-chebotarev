import DilPulsePrim
import DilPulseLabel
import Mathlib.NumberTheory.DirichletCharacter.Bounds

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

open scoped ComplexConjugate
variable {M : ℕ}

theorem coeff_bound (hm : M.Prime) (χ : DirichletCharacter ℂ M) (x : ℕ → ℝ)
    {C : ℝ} (hb : ∀ b ∈ Ico 1 M, |x b| ≤ C) : ‖coeff χ x‖ ≤ C := by
  have hm₀ : 0 ≤ (M:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hm.one_le)
  have hnorm : ‖(M:ℂ)-1‖ = (M:ℝ)-1 := by
    rw [show (M:ℂ)-1 = (((M:ℝ)-1:ℝ):ℂ) by push_cast; rfl,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hm₀]
  rw [coeff,norm_div,hnorm]
  refine le_trans ?_ (avg_flat hm C).le
  apply div_le_div_of_nonneg_right _ hm₀
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro b h
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (abs_nonneg _) (χ.norm_le_one _)).trans (hb b h)

theorem pulse_small (hm : M.Prime) (χ : DirichletCharacter ℂ M) (d : Pulse M)
    {v : ℝ} (hv : 0 < v) : ‖pulseShift χ d v‖ ≤ 1 := by
  rw [pulseShift,Complex.norm_conj]
  apply coeff_bound hm
  intro b _
  have h : (fullPulse d b v:ℝ) ≤ 1 := by exact_mod_cast (small_pulse d b).1 v hv
  unfold tableSample
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (fullPulse d b v)]

theorem pulse_integral (hl : 2 < M) (χ : DirichletCharacter ℂ M) (d : Pulse M)
    {x : ℝ} (hx : 0 ≤ x) :
    IntervalIntegrable (pulseShift χ d) volume 0 x ∧
    prim (pulseShift χ d) x = conj (coeff χ (fun b => ∫ v in (0:ℝ)..x, labelShift d b v)) := by
  let f := fun b : ℕ => fun v : ℝ => χ (b : ZMod M) * (labelShift d b v : ℂ)
  have hi : ∀ b ∈ Ico 1 M, IntegrableOn (f b) (Set.Ioc 0 x) := by
    intro b _
    exact (label_ready hl d b hx).1.1.integrable.ofReal.const_mul _
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
    exact Complex.conjLIE.integrable_comp_iff.mpr
      ((integrable_finsetSum _ hi).div_const ((M:ℂ)-1))
  · rw [prim,intervalIntegral.integral_of_le hx]
    change (∫ v in Set.Ioc 0 x, conj ((∑ b ∈ Ico 1 M, f b v) / ((M:ℂ)-1))) = _
    rw [integral_conj,integral_div,integral_finsetSum _ hi]
    simp only [f,integral_const_mul,integral_complex_ofReal,coeff,intervalIntegral.integral_of_le hx]

theorem pulse_good (hm : M.Prime) (hl : 2 < M) (χ : DirichletCharacter ℂ M)
    (d : Pulse M) : ∃ C : ℝ, GoodShift (pulseShift χ d) C := by
  refine ⟨pulseDeviation d + 1,add_nonneg (pulseDeviation_nonneg hl d) zero_le_one,?_,?_⟩
  · intro a b ha hb
    exact (pulse_integral hl χ d ha).1.symm.trans (pulse_integral hl χ d hb).1
  · intro x hx
    rw [(pulse_integral hl χ d hx).2,Complex.norm_conj]
    exact coeff_bound hm χ _ (fun b _ => (label_ready hl d b hx).2)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms coeff_bound
#print axioms pulse_small
#print axioms pulse_integral
#print axioms pulse_good
