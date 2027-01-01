import SK158BlockCost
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

/-- The pure prediction of 7.4(3), with the pivot deduction. -/
def purePrediction (a : Plan d G) (l : ℕ) : ℝ :=
  testForecast d (pureBasis d b.rows) (pureBefore d b.xOrd b.yOrd)
    (Calibration.fee (first d a) b.pr l) (Sum.elim (fun _ => U) (tCoord t)) -
  ∑ j, tCoord t j * pureBeta d b.rows b.yOrd j

private theorem predictionGroups (a : Plan d G) (l : ℕ)
    (hβ : ∀ h, (∑ j : Coord n S, if block j = h then pureBeta d b.rows b.yOrd j
      else 0) = graphB d h) :
    purePrediction d b t U a l =
      (∑ i : Padded d, U * (Calibration.fee (first d a) b.pr l +
        gamma (pureBasis d b.rows) (graphScale d) (pureBefore d b.xOrd b.yOrd) (.inl i))) +
      ∑ h : Option S, t h * ((ShortRows.size n h : ℝ) *
        Calibration.fee (first d a) b.pr l +
        (Module.finrank ℚ E : ℝ) * graphG d b h - graphB d h) := by
  rw [purePrediction, graphForecast, add_sub_assoc]
  change _ + (_ - ∑ j : Coord n S, t (block j) * pureBeta d b.rows b.yOrd j) = _
  rw [sumByDepth, ← sum_sub_distrib]
  simp_rw [hβ, mul_sub]

/-- At a fixed prefix the difference of forecasts cancels the common
difference rows. The width coefficient is the mass balance identity. -/
theorem pureForecastDiff (a : Plan d G) (l : ℕ)
    (hβ : ∀ h, (∑ j : Coord n S, if block j = h then pureBeta d b.rows b.yOrd j
      else 0) = graphB d h) :
    purePrediction d b (fun h => t h - ShortRows.delta d h) U a l -
      purePrediction d b t U a l =
    -(widthMean d a - Real.log (modulus b.pr l)) * rTotal d + graphBlocks d b := by
  rw [predictionGroups d b _ _ _ _ hβ,predictionGroups d b _ _ _ _ hβ,
    add_sub_add_left_eq_sub,← sum_sub_distrib,← massBalance d,graphBlocks,
    mul_sum,← sum_add_distrib]
  have hfee : Calibration.fee (first d a) b.pr l =
      (Module.finrank ℚ E : ℝ) * (widthMean d a - Real.log (modulus b.pr l)) := rfl
  refine sum_congr rfl fun h _ => ?_
  rw [hfee]
  ring

/-- The exact averaged prediction for a nonempty prefix range. -/
theorem meanPrediction (a : Plan d G) (hG : 0 < G)
    (hβ : ∀ h, (∑ j : Coord n S, if block j = h then pureBeta d b.rows b.yOrd j
      else 0) = graphB d h) :
    prefixMean G (fun l => purePrediction d b (fun h => t h - ShortRows.delta d h) U a l -
      purePrediction d b t U a l) =
    -(widthMean d a - logPrefix d b G) * rTotal d + graphBlocks d b := by
  have h (l : ℕ) :
      purePrediction d b (fun j => t j - ShortRows.delta d j) U a l -
      purePrediction d b t U a l =
      (-rTotal d) * (widthMean d a - Real.log (modulus b.pr l)) + graphBlocks d b := by
    rw [pureForecastDiff d b t U a l hβ]
    ring
  simp_rw [h]
  rw [prefix_plus, prefix_const hG, prefix_smul, prefix_minus, prefix_const hG,logPrefix]
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.purePrediction
#print axioms Erdos366.Skeleton.Neutral.pureForecastDiff
#print axioms Erdos366.Skeleton.Neutral.meanPrediction
