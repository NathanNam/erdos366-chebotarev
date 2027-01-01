import PulseSplit
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Analytic.Order
import Mathlib.Topology.Compactness.Lindelof

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open DirichletCharacter MeasureTheory Complex Set
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Reflection
variable {q : ℕ} [NeZero q]

/-- Zero ordinates on the critical line are countable. No zero-free
region is required on that line. -/
theorem L_countable (χ : DirichletCharacter ℂ q) :
    {t : ℝ | LFunction χ ((1:ℂ)/2 + (t:ℂ)*I) = 0}.Countable := by
  have hd : DifferentiableOn ℂ (LFunction χ) {1}ᶜ :=
    fun z hz => (differentiableAt_LFunction χ z (.inl hz)).differentiableWithinAt
  have ha := hd.analyticOnNhd isOpen_compl_singleton
  have hc : (LFunction χ ⁻¹' {0})ᶜ ∈ Filter.codiscreteWithin {1}ᶜ :=
    ha.preimage_zero_mem_codiscreteWithin (x := 2)
      (χ.LFunction_ne_zero_of_one_le_re (.inr (by norm_num)) (by norm_num))
      (by simp) (isConnected_compl_singleton_of_one_lt_rank (by simp) 1)
  have hdsc := isDiscrete_of_codiscreteWithin hc
  have hct := (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete hdsc
  apply (hct.image Complex.im).mono
  intro t ht
  refine ⟨(1:ℂ)/2 + (t:ℂ)*I, ⟨ht,?_⟩, ?_⟩
  · change (1:ℂ)/2 + (t:ℂ)*I ≠ 1
    intro he
    have hre := congrArg Complex.re he
    norm_num at hre
  · norm_num

theorem L_ae (χ : DirichletCharacter ℂ q) :
    ∀ᵐ t : ℝ, LFunction χ ((1:ℂ)/2 + (t:ℂ)*I) ≠ 0 := by
  rw [ae_iff]
  simpa using (L_countable χ).measure_zero (volume : Measure ℝ)

end Reflection
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Reflection.L_countable
#print axioms Reflection.L_ae
