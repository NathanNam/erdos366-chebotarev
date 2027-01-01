import PlanForm
import CorrFull

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch FourierTransform
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ}

theorem avg_integral (χ : DirichletCharacter ℂ M) (f : ℕ → ℕ → ℝ → ℝ)
    (h : ∀ a ∈ Ico 1 M, ∀ b ∈ Ico 1 M, IntegrableOn (f a b) (Set.Ioi 0)) :
    IntegrableOn (fun t => charAvg χ (fun a b => f a b t)) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0:ℝ), charAvg χ (fun a b => f a b t)) =
      charAvg χ (fun a b => ∫ t in Set.Ioi (0:ℝ), f a b t) := by
  let c (a b : ℕ) := (conj (χ (a : ZMod M)) * χ (b : ZMod M)).re
  let μ := volume.restrict (Set.Ioi (0:ℝ))
  have hi : ∀ a ∈ Ico 1 M, ∀ b ∈ Ico 1 M, Integrable (fun t => c a b * f a b t) μ :=
    fun a ha b hb => (h a ha b hb).integrable.const_mul _
  have hj : ∀ a ∈ Ico 1 M, Integrable (fun t => ∑ b ∈ Ico 1 M, c a b * f a b t) μ :=
    fun a ha => integrable_finsetSum _ (hi a ha)
  refine ⟨(integrable_finsetSum _ hj).div_const _, ?_⟩
  unfold charAvg
  rw [integral_div,integral_finsetSum _ hj]
  congr 1
  apply sum_congr rfl
  intro a ha
  rw [integral_finsetSum _ (hi a ha)]
  simp only [integral_const_mul,c,μ]

theorem avg_affine (χ : DirichletCharacter ℂ M) (p q : ℕ → ℕ → ℝ) (u v : ℝ) :
    charAvg χ (fun a b => (u * p a b - q a b)/v) =
    (u * charAvg χ p - charAvg χ q)/v := by
  simp only [charAvg, ← mul_div_assoc, mul_sub, ← sum_div, sum_sub_distrib]
  simp_rw [mul_left_comm (conj (χ (_ : ZMod M)) * χ (_ : ZMod M)).re u,← mul_sum]
  ring

theorem avg_div (χ : DirichletCharacter ℂ M) (p : ℕ → ℕ → ℝ) (v : ℝ) :
    charAvg χ (fun a b => p a b/v) = charAvg χ p / v := by
  simp only [charAvg, ← mul_div_assoc, ← sum_div]
  ring

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms avg_integral
#print axioms avg_affine
#print axioms avg_div
