import ProgMassSum

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ} {D : Mesh} {X Y : Profile ℕ}

theorem harmonic_kernel_int (hy : TableStep M grid Y) {R : ℝ} (hR : 0 ≤ R) :
    IntegrableOn (fun w => Global366.PulsePNT.harmonic (R/w) * meanDensity M Y w) (Set.Ico (1:ℝ) 192) := by
  have ho (q : ℕ) (_ : q ∈ range (⌊R⌋₊+1)) := outLayer_int hy R q
  refine (integrable_finsetSum _ ho).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with w hw
  exact (harmonic_layers M Y hR hw.1).symm

theorem mean_change (hm : M.Prime) (s : ℕ → ℝ → Prop)
    (hg : TableStep M grid (tableBit s)) {R : ℝ} (hR : 192 ≤ R) :
    IntegrableOn (meanKernel M (tableBit s)) (Set.Ico 1 R) ∧
    (∫ v in Set.Ico (1:ℝ) R, meanKernel M (tableBit s) v) =
      ∫ w in Set.Ico (1:ℝ) 192, Global366.PulsePNT.harmonic (R/w) * (avg M (tableSample (tableBit s) w) / w^2) := by
  have hp : 0 < R := by linarith
  let S := range (⌊R⌋₊+1)
  have hi (q : ℕ) (_ : q ∈ S) := inLayer_int hg q R
  have ho (q : ℕ) (_ : q ∈ S) := outLayer_int hg R q
  have he : Set.EqOn (meanKernel M (tableBit s))
      (fun v => ∑ q ∈ S, inLayer M (tableBit s) q v) (Set.Ico 1 R) :=
    fun _ hv => kernel_layers hm hg (zero_lt_one.trans_le hv.1) hv.2.le
  refine ⟨(integrable_finsetSum _ hi).congr ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ico] with v hv
    exact (he hv).symm
  · have he' : Set.EqOn (fun w => Global366.PulsePNT.harmonic (R/w) * meanDensity M (tableBit s) w)
        (fun w => ∑ q ∈ S, outLayer M (tableBit s) R q w) (Set.Ico 1 192) :=
      fun _ hw => harmonic_layers _ _ hp.le hw.1
    change _ = ∫ w in Set.Ico (1:ℝ) 192, Global366.PulsePNT.harmonic (R/w) * meanDensity M (tableBit s) w
    rw [setIntegral_congr_fun measurableSet_Ico he,setIntegral_congr_fun measurableSet_Ico he',
      integral_finsetSum _ hi,integral_finsetSum _ ho]
    exact sum_congr rfl fun q _ => layer_equality hg hp q

#check mean_change

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms harmonic_kernel_int
#print axioms mean_change
