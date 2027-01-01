import SK164Prefix
import SK164Windows
import SK163End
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
open Erdos366.Skeleton.Prime (Windows96 Spectral96 Estimates)

/-- Full retained Windows statement in a fixed field. A common positive
rate works for both estimates, with constants chosen before S, x and J. -/
theorem old_field_estimates {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    (h : ExceptionalField E) :
    ∃ c C₁ C₂ : ℝ, 0 < c ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ S : Finset (Gal(E/ℚ)), Estimates S c C₁ C₂ := by
  obtain ⟨c,C,hc,hC,hp⟩ := old_all_log h
  obtain ⟨b,B,hb,hB,hi⟩ := old_all_windows hc hC hp
  have hm := lt_min hc hb
  refine ⟨min c b,C,B,hm,hC,hB,fun S => ⟨?_,?_⟩⟩
  · intro t ht
    exact (hp S t ht).trans (old_rate_mono hC (min_le_left _ _) le_rfl (by linarith))
  · exact oldWindowError_mono S b B _ B hm hB (min_le_right _ _) le_rfl (hi S)

/-- Full Windows 9.6 from the unweighted estimate with the possible
exceptional contribution. The external estimate is an explicit input. -/
theorem windows96_of_exceptional (h : FixedExceptional) : Windows96 := by
  intro K _ _ _ hd
  exact old_field_estimates (h K hd)

/-- Only the imaginary fields are needed for row 49 in the register.
No unweighted estimate for any other field is needed here. -/
theorem spectral96_of_exceptional (h : OldExceptional) : Spectral96 := by
  intro K _ _ _ hi _
  obtain ⟨c,C,B,hc,hC,hB,hs⟩ := old_field_estimates (h K hi)
  exact ⟨c,C,B,hc,hC,hB,fun S _ => hs S⟩

theorem oldStages_of_exceptional (hd : OldExceptional) : EachStage (@Old) :=
  oldStages_of_density (spectral96_of_exceptional hd)

theorem upwardExceptional
    (hc : calibration74) (hn : neutral88) (hr : calls89)
    (ha : EachStage (@Prior)) (hx : EachStage (@Exchange))
    (hd : OldExceptional)
    (hpacket : Packets) (htransport : LocalTransport) (scan : Erdos366Paper.HypothesisB) :
    Erdos366.Register.s8_5 ∧ SeriesConverges ∧ ImaginaryStableSlack 0.051 ∧
      Erdos366Paper.HypothesisA 0.051 ∧ Erdos366Paper.NoSolution := by
  exact upward9 hc hn hr ha hx (oldStages_of_exceptional hd) hpacket htransport scan

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.old_field_estimates
#print axioms Erdos366.Skeleton.Neutral.windows96_of_exceptional
#print axioms Erdos366.Skeleton.Neutral.spectral96_of_exceptional
#print axioms Erdos366.Skeleton.Neutral.oldStages_of_exceptional
#print axioms Erdos366.Skeleton.Neutral.upwardExceptional
