import SK163Class
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
open Erdos366.GraphFit Finset
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.Beal.ProbeCalculus Erdos366.LeafScale
open OAI.NumberTheory.Beal.Profile OAI.NumberTheory.Beal.SpectralBound OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Cone
set_option maxHeartbeats 7600000
set_option maxRecDepth 8200

/-- Unweighted count in Windows 8430–8439, after fixed-field absorption
of an exceptional term. The offset of the logarithmic integral is fixed to
2. The constants may depend on the class. This remains an assumption. -/
def OldClassCount : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], Imaginary K →
    ∀ σ : Gal(K/ℚ), ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      |((∑ n ∈ range (⌊t⌋₊ + 1), if oldClassPrime σ n then (1:ℝ) else 0)) -
        ((oldClass σ).card : ℝ) / (Module.finrank ℚ K : ℝ) *
          (∫ u in (2:ℝ)..t, 1 / Real.log u)| ≤
        C * t * Real.exp (-(c * Real.sqrt (Real.log t)))

/-- A fixed positive exponential rate supplies the seven logarithms
needed before weighting the count by log. -/
theorem old_count_decay {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∀ᶠ t : ℝ in atTop,
      C * t * Real.exp (-(c * Real.sqrt (Real.log t))) ≤ 1 * t / (Real.log t)^7 := by
  have ht : Tendsto (fun t : ℝ => c * Real.sqrt (Real.log t)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).const_mul_atTop hc
  have hv := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 14).comp ht).const_mul
    (C / c^14)
  rw [mul_zero] at hv
  filter_upwards [eventually_gt_atTop 1,hv.eventually (ge_mem_nhds zero_lt_one)] with t h hs
  have hl := Real.log_pos h
  rw [le_div_iff₀ (pow_pos hl _)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hs (zero_le_one.trans h.le))
  dsimp only [Function.comp_apply]
  rw [mul_pow,show Real.sqrt (Real.log t)^14 = (Real.log t)^7 by
    rw [show (14:ℕ) = 2 * 7 by rfl,pow_mul,Real.sq_sqrt hl.le]]
  field_simp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.OldClassCount
#print axioms Erdos366.Skeleton.Neutral.old_count_decay
