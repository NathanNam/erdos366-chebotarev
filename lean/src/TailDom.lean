import TailEnvelope

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

/-- Local integrability and the common majorant give a genuine absolutely
convergent integral, with the omitted tail controlled at every cutoff. -/
theorem integrate_envelope (f : ℝ → ℝ)
    (hi : ∀ R : ℝ, 192 ≤ R → IntegrableOn f (Set.Ico 1 R))
    (hb : ∀ v : ℝ, 1 ≤ v → |f v| ≤ envelope v) :
    IntegrableOn f (Set.Ioi 1) ∧
    ∀ R : ℝ, 1 ≤ R →
    |(∫ v in Set.Ioi 1, f v) - (∫ v in Set.Ico 1 R, f v)| ≤ (3*Real.log R+6)/R := by
  have hfi (i : ℝ) : IntegrableOn f (Set.Ioc 1 i) := by
    apply (hi _ (le_max_left 192 (i+1))).mono_set
    intro v hv
    exact ⟨hv.1.le, (hv.2.trans_lt (lt_add_one _)).trans_le (le_max_right _ _)⟩
  have he := (envelope_tail le_rfl).1
  have hp : 0 ≤ᵐ[volume.restrict (Set.Ioi (1:ℝ))] envelope := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact envelope_pos v (le_of_lt hv)
  have hf : IntegrableOn f (Set.Ioi 1) := by
    apply integrableOn_Ioi_of_intervalIntegral_norm_bounded
      (∫ v in Set.Ioi (1:ℝ), envelope v) 1 hfi
      (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
    filter_upwards [eventually_ge_atTop (1:ℝ)] with i h
    rw [intervalIntegral.integral_of_le h]
    exact (setIntegral_mono_on (hfi i).integrable.norm (he.mono_set Set.Ioc_subset_Ioi_self)
      measurableSet_Ioc (fun v hv => by rw [Real.norm_eq_abs]; exact hb v hv.1.le)).trans
        (setIntegral_mono_set he hp (Eventually.of_forall fun _ h' => h'.1))
  refine ⟨hf,fun R hR => ?_⟩
  rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le hR,
    ← intervalIntegral.integral_Ioi_sub_Ioi hf hR,sub_sub_cancel]
  obtain ⟨hI,ht⟩ := envelope_tail hR
  rw [← ht]
  have hg := hf.mono_set (Set.Ioi_subset_Ioi hR)
  exact abs_integral_le_integral_abs.trans
    (setIntegral_mono_on hg.integrable.abs hI measurableSet_Ioi
       (fun v hv => hb v (hR.trans (le_of_lt hv))))

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms integrate_envelope
