import SK168Words
import SK168Fit
import SK168Witt
import SK160End
namespace Global366.SlotEnergy
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Read366 TrivSqZeroExt
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5600
variable {p : Nat.Primes} {F : Fontaine p}

theorem move_test (A : LiftAction (prism p)) (t : Test p) (hs : IsAlgebraic ℚ t.s) :
    D {t with s := A.g t.s} = D t := by
  unfold D
  change (if t.middle then back (prism p) (A.g t.s) else direct (prism p) (A.g t.s) t.w) = _
  rw [A.back_eq hs,A.direct_eq hs]

/-- Both input embeddings induce the same absolute value. Keep the flag,
weight and reading order. Move the chart by an isometry and use the
induced Witt action for the equality of integrated gains. -/
theorem localTransport : LocalTransport := by
  intro K _ _ _ q σ τ he x y _ t ht
  obtain ⟨g,hg,hc⟩ := local_conjugate K q σ τ he
  obtain ⟨e,hm,hθ,hφ⟩ := local_witt q g hg
  let A : LiftAction (prism q) := ⟨g,hg,e,hm,hθ,hφ⟩
  refine ⟨{t with s := A.g t.s},?_,rfl,rfl,move_test A t (fits_algebraic σ ht)⟩
  rw [← hc x,← hc y]
  exact fits_move A ht

example : LocalTransport := localTransport

end
end Global366.SlotEnergy

#print axioms Global366.SlotEnergy.move_test
#print axioms Global366.SlotEnergy.localTransport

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

/-- Eliminate input 16 from upward9 using local transport. -/
theorem upward8
    (hc : calibration74) (hn : neutral88) (hr : calls89)
    (ha : EachStage (@Prior)) (hx : EachStage (@Exchange))
    (ho : EachStage (@Old))
    (hpacket : Packets) (scan : Erdos366Paper.HypothesisB) :
    Erdos366.Register.s8_5 ∧ SeriesConverges ∧ ImaginaryStableSlack 0.051 ∧
      Erdos366Paper.HypothesisA 0.051 ∧ Erdos366Paper.NoSolution := by
  exact upward9 hc hn hr ha hx ho hpacket localTransport scan

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.upward8
