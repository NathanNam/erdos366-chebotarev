import DilBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

open Asymptotics

theorem prim_cont {p : ℝ → ℂ} {C : ℝ} (hp : GoodShift p C) :
    ContinuousOn (prim p) (Set.Ioi 0) := by
  intro x hx
  have hx' : 0 < x := hx
  have hp' : 0 ≤ x+1 := by linarith
  have h := intervalIntegral.continuousOn_primitive_interval'
    (hp.int 0 (x+1) le_rfl hp') Set.left_mem_uIcc
  rw [Set.uIcc_of_le hp'] at h
  exact (h.continuousAt (Icc_mem_nhds hx' (lt_add_one x))).continuousWithinAt

theorem prim_conv {p : ℝ → ℂ} {C : ℝ} (hp : GoodShift p C)
    {z : ℂ} (hl : 1 < z.re) (hu : z.re < 2) :
    MellinConvergent (prim p) (z-2) := by
  have h₁ : prim p =O[atTop] (fun x : ℝ => x ^ (-(0:ℝ))) := by
    apply IsBigO.of_bound C
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    simpa [min_eq_right hx] using hp.bound x (zero_le_one.trans hx)
  have h₂ : prim p =O[𝓝[>] 0] (fun x : ℝ => x ^ (-(-1:ℝ))) := by
    apply IsBigO.of_bound C
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))] with x hx hx'
    have hx₀ : 0 ≤ x := (Set.mem_Ioi.mp hx).le
    simpa [min_eq_left (Set.mem_Iio.mp hx').le,Real.norm_eq_abs,abs_of_nonneg hx₀]
      using hp.bound x hx₀
  refine mellinConvergent_of_isBigO_rpow
    ((prim_cont hp).locallyIntegrableOn measurableSet_Ioi) h₁ ?_ h₂ ?_
  · norm_num
    linarith
  · norm_num
    linarith

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms prim_cont
#print axioms prim_conv
