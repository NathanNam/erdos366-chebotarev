import SK163Theta
import SK163Count
import SK163Log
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

/-- From an unweighted count of rational primes, with the fixed-field
remainder used by Windows, obtain the needed class Chebyshev bound. -/
theorem oldTheta_of_count (h : OldClassCount) : OldClassTheta := by
  intro K _ _ _ hi σ
  obtain ⟨c,C,hc,_,hs⟩ := h K hi σ
  let a := fun n : ℕ => if oldClassPrime σ n then (1:ℝ) else 0
  let d := ((oldClass σ).card : ℝ) / Module.finrank ℚ K
  have hsum : ∀ᶠ t : ℝ in atTop,
      |(∑ n ∈ range (⌊t⌋₊ + 1), a n) - d * (∫ u in (2:ℝ)..t, 1 / Real.log u)| ≤
        1 * t / (Real.log t)^7 := by
    filter_upwards [hs,old_count_decay hc C] with t h₁ h₂
    exact h₁.trans h₂
  have he (n : ℕ) : a n * Real.log n = oldClassLog σ n := by
    simp only [a,oldClassLog,ite_mul,one_mul,zero_mul]
  simpa only [he] using old_log_weight a d 1 zero_lt_one hsum

theorem oldStages_of_theta (hd : OldClassTheta) : EachStage (@Old) :=
  oldStages_of_intervals (oldIntervals_of_theta hd)

theorem oldStages_of_count (hd : OldClassCount) : EachStage (@Old) :=
  oldStages_of_theta (oldTheta_of_count hd)

theorem upwardTheta
    (hc : calibration74) (hn : neutral88) (hr : calls89)
    (ha : EachStage (@Prior)) (hx : EachStage (@Exchange))
    (hd : OldClassTheta)
    (hpacket : Packets) (htransport : LocalTransport) (scan : Erdos366Paper.HypothesisB) :
    Erdos366.Register.s8_5 ∧ SeriesConverges ∧ ImaginaryStableSlack 0.051 ∧
      Erdos366Paper.HypothesisA 0.051 ∧ Erdos366Paper.NoSolution := by
  exact upward9 hc hn hr ha hx (oldStages_of_theta hd) hpacket htransport scan

theorem upwardCount
    (hc : calibration74) (hn : neutral88) (hr : calls89)
    (ha : EachStage (@Prior)) (hx : EachStage (@Exchange))
    (hd : OldClassCount)
    (hpacket : Packets) (htransport : LocalTransport) (scan : Erdos366Paper.HypothesisB) :
    Erdos366.Register.s8_5 ∧ SeriesConverges ∧ ImaginaryStableSlack 0.051 ∧
      Erdos366Paper.HypothesisA 0.051 ∧ Erdos366Paper.NoSolution := by
  exact upward9 hc hn hr ha hx (oldStages_of_count hd) hpacket htransport scan

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.oldTheta_of_count
#print axioms Erdos366.Skeleton.Neutral.oldStages_of_theta
#print axioms Erdos366.Skeleton.Neutral.oldStages_of_count
#print axioms Erdos366.Skeleton.Neutral.upwardTheta
#print axioms Erdos366.Skeleton.Neutral.upwardCount
