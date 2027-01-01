import TailOrth
import TailPlancherel

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open FourierTransform DirichletCharacter
open scoped ComplexConjugate RealInnerProductSpace
variable {M : ℕ} [NeZero M]

omit [NeZero M] in
theorem centered_extend (d e : Pulse M) :
    (∫ v in Set.Ioi (1:ℝ), centeredPair d e v) =
    (∫ v in Set.Ioi (0:ℝ), centeredPair d e v) := by
  rw [← integral_Ici_eq_integral_Ioi]
  symm
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Set.Ici_subset_Ioi.mpr zero_lt_one) ?_
  intro x hx
  have hx' := Set.mem_Ioi.mp hx.1
  have hx1 : x < 1 := lt_of_not_ge hx.2
  simp [centeredPair,pairWith,avg,fun a => (small_pulse e a).2 x hx' hx1,
    fun a => (small_pulse d a).2 x hx' hx1]

theorem time_kernel (hm : M.Prime) (d e : Pulse M) :
    twoArithmetic d e = -(∫ w, ∑ χ : DirichletCharacter ℂ M,
      (timePair χ d e w + timePair χ e d w) / 2) := by
  rw [twoArithmetic,centered_extend,← integral_comp_exp]
  congr 1
  apply integral_congr_ae
  filter_upwards with w
  rw [smul_eq_mul]
  exact (orth_kernel hm d e w).symm

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms centered_extend
#print axioms time_kernel
