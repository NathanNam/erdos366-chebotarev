import SK159Adm
import SK159Base
import SK159Forecast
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

private theorem upperDifference (f g f₀ g₀ : ℕ → ℝ) {ε C : ℝ}
    (hp : 0 < G) (he : ∀ l, f₀ l - g₀ l = C)
    (hf : |prefixMean G (fun l => f l - f₀ l)| ≤ ε/2)
    (hg : |prefixMean G (fun l => g l - g₀ l)| ≤ ε/2) :
    prefixMean G (fun l => f l - g l) ≤ C + ε := by
  have hh : prefixMean G (fun l => f₀ l - g₀ l) = C := by
    simp_rw [he]
    exact prefix_const hp C
  rw [prefix_minus] at hf hg hh ⊢
  linarith only [hh, (abs_le.mp hf).2, (abs_le.mp hg).1]

/-- Spectral 13481–13512 on a fixed admissible stage. Both discrepancy
estimates are for signed prefix means at the same scale G and cap U. -/
theorem coldAt (hw : Wdata x y b.family) (hp : padded d b) (ho : ordered d b)
    (hs : support d b) : Cold d b := by
  refine ⟨0,fun t hg => ⟨0,fun U _ hu sys q hc p hpr v => ?_⟩⟩
  intro ε he
  have ht := priceProfile d b t U ho hs hg hu t (fun _ => Or.inl rfl)
  have hm := mixedProfile d b t U p v ho hg hu hpr (hw.1 p v).2.1
  filter_upwards [hc.2.2 (ε/2) (half_pos he),eventually_gt_atTop 0,
    localBasis_bounded d b p v] with G hG hpos hbound
  change prefixMean G (fun l => coldChange d b t U (q G) sys p v l) ≤ _
  simp_rw [coldChange_eq]
  exact upperDifference
    (fun l => increment (XZ d (q G)) sys b.pr l (mixedRows d (localBasis d b p v))
      (localDepth d b t U p v))
    (fun l => increment (first d (q G)) sys b.pr l (pureBasis d b.rows)
      (Sum.elim (fun _ => U) (tCoord t)))
    (mixedPrediction d b t U p v (q G)) (purePrediction d b t U (q G))
    hpos (coldPrediction d b t U p v hp ho (q G))
    (hG.2 _ (localBasis_bijective d b p v) hbound _ hm.1 hm.2)
    (hG.1 U hu.1.le le_rfl _ ht.1 ht.2)

theorem coldStages : EachStage (@Cold) := by
  intro K _ _ _ _ a c _ T hw _ m _ _ I J M _ _ _ D _ Z _ u _ st h k
  apply coldAt D (st k) _ (h.pad k) (h.order k) (h.outside k)
  rwa [h.family k]

/-- Remove exactly input 7. The calibration existence and the exchange
estimate are still explicit hypotheses. -/
theorem upward10
    (hc : calibration74) (hn : neutral88) (hr : calls89)
    (ha : EachStage (@Prior)) (hx : EachStage (@Exchange))
    (ho : EachStage (@Old)) (hf : EachStage (@Fee))
    (hpacket : Packets) (htransport : LocalTransport) (scan : Erdos366Paper.HypothesisB) :
    Erdos366.Register.s8_5 ∧ SeriesConverges ∧ ImaginaryStableSlack 0.051 ∧
      Erdos366Paper.HypothesisA 0.051 ∧ Erdos366Paper.NoSolution := by
  exact upward11 hc hn hr ha hx coldStages ho hf hpacket htransport scan

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.coldAt
#print axioms Erdos366.Skeleton.Neutral.coldStages
#print axioms Erdos366.Skeleton.Neutral.upward10
