import DilGrowth

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open Complex (I)

theorem edge_limit {K : ℂ → ℂ} (hk : tempered K) {η : ℝ} (he : 0 < η)
    {l : Filter ℝ} (ht : Tendsto (fun t : ℝ => |t|) l atTop) :
    Tendsto (edgeWave (remainderWave (smoothed K η))) l (𝓝 0) := by
  obtain ⟨C,k,hC⟩ := hk
  let H := smoothed K η
  let A := ‖H 1‖ + ‖deriv H 1‖
  have hb : Tendsto (fun t : ℝ => (C * Real.exp (η*4) * (|t|^k * Real.exp (-|t|)) +
      A/|t|) * |(9/8:ℝ)-1/2|) l (𝓝 0) := by
    have h := (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp ht).const_mul
      (C * Real.exp (η*4))).add (ht.const_div_atTop A)
    simpa only [Function.comp_def,mul_zero,zero_add,zero_mul] using h.mul_const |(9/8:ℝ)-1/2|
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop η⁻¹)] with t h1 h2
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [Set.uIoc_of_le (by norm_num : (1:ℝ)/2 ≤ 9/8)] at hx
  let z := (x:ℂ)+(t:ℂ)*I
  have hr : z.re = x := by simp [z]
  have hi : z.im = t := by simp [z]
  have ha : 1/2 ≤ z.re := by rw [hr]; exact hx.1.le
  have hu : z.re ≤ 9/8 := by rw [hr]; exact hx.2
  have hT : 1 ≤ |z.im| := by rwa [hi]
  have hT' : η⁻¹ ≤ |z.im| := by rwa [hi]
  have h := (remainder_bound H z hT).trans
    (add_le_add_left (smoothed_bound he ha hu hT' (hC z ha hu hT)) _)
  rw [hi] at h
  exact h

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms edge_limit
