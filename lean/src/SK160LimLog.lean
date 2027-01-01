import SK160LimRate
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
set_option maxHeartbeats 7600000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
  (b : Stage d) (t : Option S → ℝ) (U : ℝ)

/-- Half the log of the grouped finite fee differs from the nominal
log size by a term tending to zero. No lower bound for the measured
square mean is needed because the fee uses the prescribed cap. -/
theorem feeLog_limit (m Y : ℕ → ℝ) (c : ℝ) (hm : Tendsto m atTop atTop)
    (hY : ∀ᶠ G : ℕ in atTop,
      Real.exp (m G) ≤ Y G ∧ Y G ≤ Real.exp (m G + tiny 1 G)) :
    Tendsto (fun G =>
      let t := Real.sqrt (1 + Y G ^ 2)
      Real.log (t ^ 2 + c * t) / 2 - m G) atTop (𝓝 0) := by
  let s := fun G => Real.exp (-m G)
  let t := fun G => Real.sqrt (1 + Y G ^ 2)
  have hs : Tendsto s atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp hm
  have hy : Tendsto (fun G => Y G * s G) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := 1))
      (show Tendsto (fun G => Real.exp (tiny 1 G)) atTop (𝓝 1) by
        simpa using feeTinyOne.rexp) ?_ ?_
    · filter_upwards [hY] with G hG
      have h := mul_le_mul_of_nonneg_right hG.1 (Real.exp_pos (-m G)).le
      rwa [← Real.exp_add,add_neg_cancel,Real.exp_zero] at h
    · filter_upwards [hY] with G hG
      have h := mul_le_mul_of_nonneg_right hG.2 (Real.exp_pos (-m G)).le
      rwa [← Real.exp_add,show m G + tiny 1 G + -m G = tiny 1 G by ring] at h
  have ht : Tendsto (fun G => t G * s G) atTop (𝓝 1) := by
    have h := ((hs.pow 2).add (hy.pow 2)).sqrt
    simp only [zero_pow (by decide : 2 ≠ 0),one_pow,zero_add,Real.sqrt_one] at h
    refine h.congr' (Eventually.of_forall fun G => ?_)
    dsimp only [t]
    rw [show s G ^ 2 + (Y G * s G) ^ 2 = (1 + Y G ^ 2) * s G ^ 2 by ring,
      Real.sqrt_mul (by positivity),Real.sqrt_sq (Real.exp_pos _).le]
  let z := fun G => (t G * s G)^2 + c * (t G * s G) * s G
  have hz : Tendsto z atTop (𝓝 1) := by
    simpa only [one_pow,mul_zero,add_zero,z] using
      (ht.pow 2).add (((tendsto_const_nhds (x := c)).mul ht).mul hs)
  have hlog : Tendsto (fun G => Real.log (z G) / 2) atTop (𝓝 0) := by
    simpa using (hz.log one_ne_zero).div_const 2
  refine hlog.congr' ?_
  filter_upwards [hz.eventually (lt_mem_nhds zero_lt_one)] with G hG
  change _ = Real.log (t G ^ 2 + c * t G) / 2 - m G
  have hEq : t G ^ 2 + c * t G = z G * Real.exp (m G) ^ 2 := by
    unfold z s
    rw [Real.exp_neg]
    have hp := Real.exp_pos (m G)
    field_simp
  rw [hEq,Real.log_mul hG.ne' (by positivity),Real.log_pow,Real.log_exp]
  push_cast
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.feeLog_limit
