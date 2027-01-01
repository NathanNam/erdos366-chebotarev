import CorrAxis
import BandMass
import Mathlib.MeasureTheory.Function.L2Space

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
open GainLink.Packet Finset Filter MeasureTheory Spectral93
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace Corr
open BandArch

variable {M a : ℕ} {X : Profile ℕ}

theorem axis_nonneg (X : Profile ℕ) (a : ℕ) (w : ℝ) : 0 ≤ axis X a w := by
  unfold axis
  positivity

theorem axis_memLp (h : IntegrableOn (fun t : ℝ => (X a (1/t):ℝ) * (X a (1/t):ℝ))
    (Set.Ioi (0:ℝ))) : MemLp (axis X a) 2 volume := by
  have hs : Integrable (fun w : ℝ => axis X a w ^ 2) := by
    have h' := axis_integrable_iff X X a a 0
    rw [neg_zero, Real.exp_zero] at h'
    simpa only [sq,sub_zero] using h'.mp h
  have hm : AEMeasurable (axis X a) volume := by
    have he : (fun w : ℝ => Real.sqrt (axis X a w ^ 2)) = axis X a :=
      funext fun w => Real.sqrt_sq (axis_nonneg X a w)
    rw [← he]
    exact hs.aemeasurable.sqrt
  exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hs

theorem table_axis_memLp {D : Mesh} (hx : TableStep M D X) (ha : a ∈ Ico 1 M) :
    MemLp (axis X a) 2 volume :=
  axis_memLp (corr_table_integrable hx hx ha ha zero_lt_one)

theorem pulse_axis_memLp (d : Pulse M) (a : ℕ) : MemLp (axis (fullPulse d) a) 2 volume := by
  apply axis_memLp
  rw [physical_freq_integrable_iff]
  let g (v : ℝ) := (fullPulse d a v:ℝ)/v^2
  have hi : IntegrableOn g (Set.Ici (1:ℝ)) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr (full_integrable d a)
  refine (hi.integrable_indicator measurableSet_Ici).integrableOn.congr_fun ?_ measurableSet_Ioi
  intro t _
  dsimp only
  rw [one_mul]
  by_cases h : 1 ≤ t
  · rw [Set.indicator_of_mem (show t ∈ Set.Ici (1:ℝ) from h)]
    have ht : fullPulse d a t ≤ 1 := truncated_binary _ _ _ _ _ _ _
    have he : fullPulse d a t = 0 ∨ fullPulse d a t = 1 := by omega
    rcases he with ht|ht <;> simp [g,ht]
  · have hz : fullPulse d a t = 0 := by simp [fullPulse,pulseTable,truncatedAt,Set.mem_Ico,h]
    rw [Set.indicator_of_notMem (show t ∉ Set.Ici (1:ℝ) from h)]
    simp [hz]

theorem axis_sq_norm (X : Profile ℕ) (a : ℕ) :
    (∫ w : ℝ, axis X a w ^ 2) =
      ∫ v in Set.Ioi (0:ℝ), (X a v:ℝ)^2 / v^2 := by
  have h := physical_axis X X a a 0
  rw [physical_freq] at h
  simpa only [neg_zero,zero_div, Real.exp_zero,one_mul,sub_zero,sq] using h.symm

end Corr
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms axis_memLp
#print axioms table_axis_memLp
#print axioms pulse_axis_memLp
#print axioms axis_sq_norm
