import PlanOrth
import PlanForm

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch FourierTransform
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

theorem sum_charForm {M : ℕ} [NeZero M] (hm : M.Prime) (X Y : Profile ℕ) :
    totalArch M X Y = ∑ χ : DirichletCharacter ℂ M, charForm χ X Y := by
  unfold charForm massAt regAt refAt
  simp only [sub_mul, ← mul_div_assoc, mul_add, ← sum_div, sum_sub_distrib, sum_add_distrib]
  rw [charAvg_conductor hm, ← mul_sum, charAvg_sum hm, charAvg_sum hm, charAvg_sum hm,
    charAvg_sign' hm, charAvg_sign hm]
  unfold totalArch physicalArch zeroCov contribution avg
  simp only [sum_sub_distrib, ← sum_div, sum_add_distrib, ← mul_sum]
  ring

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms sum_charForm
