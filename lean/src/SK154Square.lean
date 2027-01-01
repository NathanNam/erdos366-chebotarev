import SK149End
import FitComplete
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
open Erdos366.GraphFit Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 9000
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n)

/- Changing the row to Euclidean coordinates equals changing the column
in the opposite direction, also for the newly inserted rows. -/
omit [IsGalois ℚ E] in
theorem stageEvalHex (τ : E →ₐ[ℚ] ℂ) (w : Coord n S → ℂ) (a : Coord n S → E) :
    (∑ j, euclideanRow a τ j * w j) = ∑ j, τ (a j) * hexCol w j := by
  simp only [Fintype.sum_sum_type,hexCol,symCol,euclideanRow,
    Sum.elim_inl,Sum.elim_inr,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

variable (b : Stage d) (g : Erdos366.DMap.Padding d)

/-- The graph in the upper theorem includes the explicit spanning rows.
They and the unpadded columns account for the coefficient two. -/
theorem stageSquare (hp : padded d b)
    (ha : ∀ i, b.a i = g.scale i.val)
    (haux : ∀ i j, (b.rows (.inr (.inl i)) j : E) = g.aux i j)
    (τ : E →ₐ[ℚ] ℂ) (w : Coord n S → ℂ) :
    graphSquare d b τ w = Erdos366.DMap.graphSq d g τ (hexCol w) := by
  have unit (j : Coord n S) :
      (∑ i, τ (if j = i then (1:E) else 0) * hexCol w i) = hexCol w j := by
    simp
  have idrow (j : Coord n S) :
      (∑ i, τ (b.rows (.inr (.inr j)) i : E) * hexCol w i) = hexCol w j := by
    simp [hp.2.1]
  have act (i : ↥d.positiveMass) (j : Coord n S) :
      (b.rows (.inl i) j : E) = g.scale i.val * d.rows.packetRows i.val j := by
    rw [(hp.1 i).2 j,ha]
  have mass (i : ↥d.positiveMass) :
      -2 * scaledMass d (.inl i) =
        -2 * B (counts d.marked i.val) / (Module.finrank ℚ E : ℝ) := by
    change -2 * (B (counts d.marked i.val) / (Module.finrank ℚ E : ℝ)) = _
    rw [mul_div_assoc]
  have splitSum (f : Padded d → ℝ) : (∑ i, f i) =
      (∑ i : ↥d.positiveMass, f (.inl i)) +
      ((∑ j : Coord n S, f (.inr (.inl j))) + ∑ j : Coord n S, f (.inr (.inr j))) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  unfold graphSquare Erdos366.DMap.graphSq
  simp_rw [stageEvalHex,unit]
  rw [splitSum]
  rw [Finset.sum_subtype d.positiveMass (p := fun i => i ∈ d.positiveMass) (fun _ => Iff.rfl)]
  simp_rw [mass,act,haux,idrow]
  simp only [scaledMass,Sum.elim_inr,mul_zero,Real.exp_zero,one_mul]
  ring
end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.stageEvalHex
#print axioms Erdos366.Skeleton.Neutral.stageSquare
