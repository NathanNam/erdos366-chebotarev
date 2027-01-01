import SK149Stages
import SK149Delta
import SK149Mass

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8100

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n)

def frameBlocks : ℝ :=
  (n:ℝ) * Fixed.intervalR *
    ((Module.finrank ℚ E:ℝ) * (n+1:ℝ) * (n * Fixed.intervalB) -
     (Module.finrank ℚ E:ℝ) * gram n) +
  ∑ j, R (d.scalar j) / (Module.finrank ℚ E:ℝ) * B (d.scalar j)

def corrected (b : Stage d) (k : ℕ) (h : Option S) : ℝ :=
  ShortRows.delta d h * (graphB d h - (Module.finrank ℚ E:ℝ) *
    (graphG d b h + (ShortRows.size n h:ℝ) * (k:ℝ)))

theorem shiftBlocks (b : Stage d) (k : ℕ) :
    graphBlocks d b - (k:ℝ) * rTotal d = ∑ h : Option S, corrected d b k h := by
  rw [graphBlocks, ← massBalance d, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro h _
  unfold corrected
  ring

theorem targetBlocks (hn : 0 < n) (he : Even n) :
    (∑ h : Option S, ShortRows.delta d h *
      (graphB d h - (Module.finrank ℚ E:ℝ) * baseG (n := n) h)) = frameBlocks d := by
  rw [Fintype.sum_option,deltaSym d hn he,logSym d hn he]
  simp only [baseG,deltaSingle,logSingle,mul_zero,sub_zero,frameBlocks]

theorem sumBlocks (st : ℕ → Stage d) (hn : 0 < n) (he : Even n) (hg : BlockLimit d st) :
    Tendsto (fun k : ℕ => graphBlocks d (st k) - (k:ℝ) * rTotal d) atTop
      (𝓝 (frameBlocks d)) := by
  rw [← targetBlocks d hn he]
  simp only [shiftBlocks]
  apply tendsto_finsetSum
  intro h _
  exact (tendsto_const_nhds.sub ((hg h).const_mul _)).const_mul _

end
end Erdos366.Skeleton.Neutral
