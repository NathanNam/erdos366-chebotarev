import CorrModBound

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {M a b : ℕ} {X Y : Profile ℕ}

theorem reg_limit (hx : SmallAt X a) (hy : SmallAt Y b) (ha : a ∈ Ico 1 M)
    (hb : b ∈ Ico 1 M) (hc : CommonCuts M X Y) (hm : Modulus X Y a b) :
    Tendsto (fun R : ℝ => regular (physical (trim R X) (trim R Y) a b)) atTop
      (𝓝 (regular (physical X Y a b))) := by
  obtain ⟨C,_,hC⟩ := hm
  unfold regular
  refine tendsto_integral_filter_of_dominated_convergence (guardReg C) ?_ ?_
    (guard_integrable C) ?_
  · filter_upwards [eventually_ge_atTop (192:ℝ)] with R hR
    obtain ⟨D,hD,hD'⟩ := hc R hR
    exact (finite_integrable hD hD' ha hb).1.aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (192:ℝ)] with R hR
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact reg_bound (hx.cut R) (hy.cut R) (hC R hR) t ht
  · filter_upwards with t
    have h1 := physical_tendsto hx hy ha hb hc zero_lt_one
    have hu := physical_tendsto hx hy ha hb hc (Real.exp_pos (-t))
    exact (((h1.const_mul (Real.exp (-t))).sub hu).div_const (1-Real.exp (-t)))

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms reg_limit
