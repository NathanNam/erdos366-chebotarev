import CorrPoint
import CorrFinite

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {M a b : ℕ} {X Y : Profile ℕ} {u : ℝ}

theorem CommonCuts.swap (h : CommonCuts M X Y) : CommonCuts M Y X := by
  intro R hR
  obtain ⟨D,hx,hy⟩ := h R hR
  exact ⟨D,hy,hx⟩

theorem common_two (hm : 2 < M) (d e : Pulse M) :
    CommonCuts M (fullPulse d) (fullPulse e) := by
  intro R hR
  obtain ⟨D,_,_,hd,he,_,_⟩ := two_pulse_mesh hm d e hR
  rw [trim_pulse,trim_pulse]
  exact ⟨D,hd,he⟩

theorem common_fixed (hm : 2 < M) (d : Pulse M) (s : ℕ → ℝ → Prop)
    (hs : TableStep M grid (tableBit s)) : CommonCuts M (fullPulse d) (tableBit s) := by
  intro R hR
  obtain ⟨D,_,_,hd,_,_,hg⟩ := two_pulse_mesh hm d d hR
  rw [trim_pulse]
  exact ⟨D,hd,trim_test_step s hs hR (hg _ hs)⟩

theorem physical_cap (hx : SmallAt X a) (hy : SmallAt Y b) (hu : 0 < u) :
    ‖physical X Y a b u‖ ≤ min 1 u := by
  unfold physical
  apply le_trans (norm_integral_le_of_norm_le (cap_integrable u).integrableOn
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => product_cap hx hy hu ht)))
  unfold unitCap
  rw [setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_self_of_subset_right (Set.Ioc_subset_Ioi_self),setIntegral_const,smul_eq_mul,
    mul_one,Real.volume_real_Ioc_of_le (le_min zero_le_one hu.le),sub_zero]

theorem ref_bound (hx : SmallAt X a) (hy : SmallAt Y b) (t : ℝ) :
    ‖logRef (physical X Y a b) t‖ ≤ Real.exp (-t) := by
  have he := Real.exp_pos (-t)
  rw [logRef,norm_div,Real.norm_of_nonneg (by positivity : 0 ≤ 1+Real.exp (-t))]
  exact (div_le_self (norm_nonneg _) (le_add_of_nonneg_right he.le)).trans
    ((physical_cap hx hy he).trans (min_le_right _ _))

theorem ref_limit (hx : SmallAt X a) (hy : SmallAt Y b) (ha : a ∈ Ico 1 M)
    (hb : b ∈ Ico 1 M) (hc : CommonCuts M X Y) :
    Tendsto (fun R : ℝ => reflected (physical (trim R X) (trim R Y) a b)) atTop
      (𝓝 (reflected (physical X Y a b))) := by
  unfold reflected
  refine tendsto_integral_filter_of_dominated_convergence (fun t => Real.exp (-t)) ?_ ?_
    (integrableOn_exp_neg_Ioi 0) ?_
  · filter_upwards [eventually_ge_atTop (192:ℝ)] with R hR
    obtain ⟨D,hD,hD'⟩ := hc R hR
    exact (finite_integrable hD hD' ha hb).2.aestronglyMeasurable
  · filter_upwards with R
    filter_upwards with t
    exact ref_bound (hx.cut R) (hy.cut R) t
  · filter_upwards with t
    exact (physical_tendsto hx hy ha hb hc (Real.exp_pos (-t))).div_const _

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms CommonCuts.swap
#print axioms common_two
#print axioms common_fixed
#print axioms physical_cap
#print axioms ref_bound
#print axioms ref_limit
