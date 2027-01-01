import SK158Gaps
import SK158Forecast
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

private def pureIncrement (a : Plan d G) (l : ℕ) (sys : WindowPrice.System E) : ℝ :=
  increment (first d a) sys b.pr l (pureBasis d b.rows)
    (Sum.elim (fun _ => U) (tCoord t))

private theorem commonBasePrice (a : Plan d G) (l : ℕ) (sys : WindowPrice.System E) :
    Calibration.net (first d a) sys.C (lower d b t U a l) -
    Calibration.net (first d a) sys.C (plain d b t U a l) =
    pureIncrement d b (fun h => t h - ShortRows.delta d h) U a l sys -
    pureIncrement d b t U a l sys := by
  unfold Calibration.net pureIncrement increment
  dsimp only
  rw [← sub_div, ← sub_div, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
  rfl

private theorem compareForecasts (f g f₀ g₀ : ℕ → ℝ) {ε : ℝ}
    (hf : |prefixMean G (fun l => f l - f₀ l)| ≤ ε/2)
    (hg : |prefixMean G (fun l => g l - g₀ l)| ≤ ε/2) :
    prefixMean G (fun l => f l - g l) ≤
      prefixMean G (fun l => f₀ l - g₀ l) + ε := by
  rw [prefix_minus] at hf hg
  rw [prefix_minus,prefix_minus]
  linarith only [(abs_le.mp hf).2, (abs_le.mp hg).1]

/-- Two uses of the pure discrepancy bound at the same scale. The absolute
values bound the signed averages as stated in the calibration hypothesis. -/
theorem priceOfBeta (ho : ordered d b) (hs : support d b)
    (hβ : ∀ h, (∑ j : Coord n S, if block j = h then pureBeta d b.rows b.yOrd j
      else 0) = graphB d h) : Price d b := by
  refine ⟨0,fun t hg => ⟨0,fun U _ hu sys q hc => ?_⟩⟩
  intro ε he
  let s := fun h => t h - ShortRows.delta d h
  have ht := priceProfile d b t U ho hs hg hu t (fun _ => Or.inl rfl)
  have hl := priceProfile d b t U ho hs hg hu s (fun _ => Or.inr rfl)
  filter_upwards [hc.2.2 (ε/2) (half_pos he),eventually_gt_atTop 0] with G hG hp
  rw [← meanPrediction d b t U (q G) hp hβ, coldPrice]
  simp_rw [commonBasePrice]
  exact compareForecasts
    (fun l => pureIncrement d b s U (q G) l sys)
    (fun l => pureIncrement d b t U (q G) l sys)
    (purePrediction d b s U (q G)) (purePrediction d b t U (q G))
    (hG.1 U hu.1.le le_rfl _ hl.1 hl.2)
    (hG.1 U hu.1.le le_rfl _ ht.1 ht.2)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.priceOfBeta
