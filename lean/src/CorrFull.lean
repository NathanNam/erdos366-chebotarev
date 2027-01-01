import CorrLimit

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

theorem integral_major_limit {F : ℝ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ioi 0))
    (hF : ∀ R, 192 ≤ R → IntegrableOn (F R) (Set.Ioi 0))
    (hbound : ∀ R, 192 ≤ R → ∀ t, 0 < t → ‖F R t‖ ≤ g t)
    (hl : ∀ t, Tendsto (fun R => F R t) atTop (𝓝 (f t))) :
    IntegrableOn f (Set.Ioi 0) := by
  apply Integrable.mono' hg
  · have hmax : Tendsto (fun R : ℝ => max 192 R) atTop atTop :=
      tendsto_atTop_mono (fun R => le_max_right _ _) tendsto_id
    apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℝ)
      (f := fun R => F (max 192 R))
    · exact fun R => (hF _ (le_max_left _ _)).aestronglyMeasurable
    · exact Eventually.of_forall fun t => (hl t).comp hmax
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    apply le_of_tendsto (hl t).norm
    filter_upwards [eventually_ge_atTop (192:ℝ)] with R hR
    exact hbound R hR t ht

theorem full_integrals {M a b : ℕ} {X Y : Profile ℕ}
    (hx : Controlled M X) (hy : Controlled M Y) (hc : CommonCuts M X Y)
    (ha : a ∈ Ico 1 M) (hb : b ∈ Ico 1 M) :
    IntegrableOn (logReg (physical X Y a b)) (Set.Ioi 0) ∧
    IntegrableOn (logRef (physical X Y a b)) (Set.Ioi 0) := by
  have hxa := (hx a ha).1
  have hyb := (hy b hb).1
  obtain ⟨C,_,hC⟩ := variation_modulus hxa hyb ha hb hc (hy b hb).2
  let P := fun R => physical (trim R X) (trim R Y) a b
  have hfin (R : ℝ) (hR : 192 ≤ R) :
      IntegrableOn (logReg (P R)) (Set.Ioi 0) ∧ IntegrableOn (logRef (P R)) (Set.Ioi 0) := by
    obtain ⟨D,hD,hD'⟩ := hc R hR
    exact finite_integrable hD hD' ha hb
  have hlim (u : ℝ) (hu : 0 < u) := physical_tendsto hxa hyb ha hb hc hu
  constructor
  · refine integral_major_limit (F := fun R => logReg (P R))
      (guard_integrable C) (fun R hR => (hfin R hR).1)
      (fun R hR => reg_bound (hxa.cut R) (hyb.cut R) (hC R hR)) ?_
    intro t
    exact (((hlim 1 zero_lt_one).const_mul (Real.exp (-t))).sub
      (hlim _ (Real.exp_pos (-t)))).div_const (1-Real.exp (-t))
  · refine integral_major_limit (F := fun R => logRef (P R))
      (integrableOn_exp_neg_Ioi 0) (fun R hR => (hfin R hR).2)
      (fun R _ t _ => ref_bound (hxa.cut R) (hyb.cut R) t) ?_
    intro t
    exact (hlim _ (Real.exp_pos (-t))).div_const (1+Real.exp (-t))

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms integral_major_limit
#print axioms full_integrals
