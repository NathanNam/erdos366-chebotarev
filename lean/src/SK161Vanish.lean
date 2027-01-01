import SK161Loss
import SK161Bands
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

variable (q : ∀ G : ℕ, Plan d G)

omit [IsGalois ℚ E] in
theorem oldLoss_bound (hg : geometry d q) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ G : ℕ in atTop, oldLoss d (q G) ≤ K / (G:ℝ)^188 := by
  obtain ⟨C,hC,h⟩ := old_large_log_bound d q hg
  have hc := oldCap_pos d
  refine ⟨reciprocalCap d * C,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with G hG hg0
  unfold oldLoss
  refine (mul_le_mul_of_nonneg_left hG (by positivity : 0 ≤ reciprocalCap d / (G:ℝ)^190)).trans_eq ?_
  field_simp

omit [IsGalois ℚ E] in
/-- The total error on the moving prime set tends to zero by elementary
prime bounds. No price law or Frobenius distribution estimate is used. -/
theorem oldLoss_vanish (hg : geometry d q) : Tendsto (fun G => oldLoss d (q G)) atTop (𝓝 0) := by
  obtain ⟨K,_,he⟩ := oldLoss_bound d q hg
  refine squeeze_zero' (Eventually.of_forall fun G => ?_) he
    (tendsto_const_div_atTop_nhds_zero_nat K |>.comp
      (tendsto_pow_atTop (by decide : 188 ≠ 0)) |>.congr (fun G => ?_))
  · exact mul_nonneg (div_nonneg (oldCap_pos d).le (by positivity)) (sum_nonneg
      fun p _ => div_nonneg (Real.log_nonneg (by exact_mod_cast p.property.one_le)) (Nat.cast_nonneg _))
  · simp

/-- The precise effect on the existing premise, in both directions. -/
theorem oldEstimate_iff (sys : WindowPrice.System E) (hg : geometry d q) :
    oldEstimate d b sys q ↔
    smallLE (fun G => oldTotal d (q G))
      (fun G => prefixMean G (fun l => ∑ p ∈ large d (q G), oldCredit d b (q G) sys l p)) := by
  have ht := oldLoss_vanish d q hg
  constructor <;> intro h ε he <;>
    filter_upwards [h (ε/2) (by positivity),eventually_gt_atTop 0,
      ht.eventually (Metric.ball_mem_nhds 0 (half_pos he))] with G hG h0 hL
  · simp_rw [old_split d b (q G) sys _ h0] at hG
    rw [prefix_minus,prefix_const h0] at hG
    rw [Real.dist_eq,sub_zero,abs_lt] at hL
    linarith only [hG,hL.1]
  · simp_rw [old_split d b (q G) sys _ h0]
    rw [prefix_minus,prefix_const h0]
    rw [Real.dist_eq,sub_zero,abs_lt] at hL
    linarith only [hG,hL.2]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.oldLoss_bound
#print axioms Erdos366.Skeleton.Neutral.oldLoss_vanish
#print axioms Erdos366.Skeleton.Neutral.oldEstimate_iff
