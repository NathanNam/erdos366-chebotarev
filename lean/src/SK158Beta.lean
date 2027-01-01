import SK158Pivots
import SK158Integral
import SK158Count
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

/-- Summing across all available positive layers counts each order once
per unit. A zero order has no layer in this sum. -/
theorem pivotMass (hp : padded d b) (ho : ordered d b) (g : Gal(E/ℚ)) {u : ℝ}
    (hu : 0 < u) (h : Option S) (c : ℝ) :
    (∑ j : Coord n S with block j = h, ∑ a : Fin (Fintype.card L),
      if b.yOrd j ∈ pivots (pureLayer d b.rows b.yOrd g u (a.val+1)) then c else 0) =
    ((∑ i, ShortRows.orders d h g u i : ℕ) : ℝ) * c := by
  rw [Finset.sum_comm,← liveSum d g hu h,Nat.cast_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => pivotWeight d b hp ho g hu (Nat.succ_pos a.val) h c

/-- The Dprice pivot deduction, summed within one block.
The same midpoint is used for every level and every row of each mesh cell. -/
theorem blockBeta (hp : padded d b) (ho : ordered d b) (h : Option S) :
    (∑ j : Coord n S, if block j = h then pureBeta d b.rows b.yOrd j else 0) =
      graphB d h := by
  rw [← Finset.sum_filter,graphB_mid]
  unfold pureBeta
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hlo : 0 < d.mesh.z m.val := d.mesh.positive.trans_le
    (d.mesh.increasing.monotoneOn (Nat.zero_le _) m.isLt.le (Nat.zero_le _))
  have hhi := hlo.trans (d.mesh.increasing m.isLt.le m.isLt (Nat.lt_succ_self _))
  have hu : 0 < (d.mesh.z m.val + d.mesh.z (m.val+1))/2 := by positivity
  exact pivotMass d b hp ho g hu h _

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pivotMass
#print axioms Erdos366.Skeleton.Neutral.blockBeta
