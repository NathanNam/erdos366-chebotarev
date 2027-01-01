import SK157End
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

/-- A common change of height acts on the sum of the coefficients
of exactly the coordinates in its block. -/
theorem sumByDepth (u : Coord n S → ℝ) :
    (∑ j : Coord n S, t (block j) * u j) =
      ∑ h : Option S, t h * ∑ j : Coord n S, if block j = h then u j else 0 := by
  simp_rw [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp [mul_ite]

private theorem chargeByRank (W : ℝ) (u : Coord n S → ℝ) (h : Option S) :
    (∑ j : Coord n S, if block j = h then W + u j else 0) =
      (ShortRows.size n h : ℝ) * W +
        ∑ j : Coord n S, if block j = h then u j else 0 := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  cases h <;> simp [block,ShortRows.size,sum_add_distrib]

/-- The entire difference-row group is fixed. The other rows contribute
the common width charge per coordinate and their full embedding sum. -/
theorem graphForecast (W : ℝ) :
    testForecast d (pureBasis d b.rows) (pureBefore d b.xOrd b.yOrd)
        W (Sum.elim (fun _ => U) (tCoord t)) =
      (∑ i : Padded d, U * (W + gamma (pureBasis d b.rows) (graphScale d)
        (pureBefore d b.xOrd b.yOrd) (.inl i))) +
      ∑ h : Option S, t h * ((ShortRows.size n h : ℝ) * W +
        (Module.finrank ℚ E : ℝ) * graphG d b h) := by
  unfold testForecast
  dsimp only
  rw [Fintype.sum_sum_type]
  refine congrArg (_ + ·) ?_
  change (∑ j : Coord n S, t (block j) * (W +
    gamma (pureBasis d b.rows) (graphScale d) (pureBefore d b.xOrd b.yOrd) (.inr j))) = _
  rw [sumByDepth]
  have hn : (Module.finrank ℚ E : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  refine sum_congr rfl fun h _ => ?_
  rw [chargeByRank,graphG,mul_div_cancel₀ _ hn]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sumByDepth
#print axioms Erdos366.Skeleton.Neutral.graphForecast
