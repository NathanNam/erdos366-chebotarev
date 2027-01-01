import SK160Old
import SK160Aggregate
import SK160Continuous
import SK160Nominal
import SK160Lim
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

variable (q : ∀ G : ℕ, Plan d G)

/-- The current grid can be frozen at one good index. For each leaf the
raw constant converges and the length error is smaller than every inverse
power, which is necessary because it multiplies a growing logarithm. -/
theorem feeLeaf (hi : Imaginary E) (hg : geometry d q) (i : ↥d.positiveMass) (l : L) :
    smallLE (fun G => currentBill d (q G) i l) (fun G => targetBill d (q G) i l) := by
  obtain ⟨C,k,_,he⟩ := hg.1
  obtain ⟨G₀,h₀⟩ := he.exists
  let V := ((q G₀).current i).filter (fun z => z.1 = l)
  have hV (z) (hz : z ∈ V) : z.1 = l := (mem_filter.mp hz).2
  have hfix : ∀ᶠ G in atTop, ((q G).current i).filter (fun z => z.1 = l) = V := by
    filter_upwards [he] with G h
    rw [current_unique d (q G) (q G₀) h.1 h₀.1 i]
  let f := SlotEnergy.indicator d.marked i.val l
  have hA : Tendsto (fun G => (∑ φ : E →+* ℂ, rawAt d (q G) V φ) / Module.finrank ℚ E)
      atTop (𝓝 (sourceA d.mesh.N d.mesh.z f / share d l)) := by
    have hx := (tendsto_finsetSum univ fun φ _ => feeKernelLimit d q l V hV φ).div_const
      (Module.finrank ℚ E : ℝ)
    rw [show (∑ φ : E →+* ℂ, directFee V (plainCell (share d l)⁻¹) φ) / Module.finrank ℚ E =
      sourceA d.mesh.N d.mesh.z f / share d l from nominalA d (q G₀) i l h₀.1 hi] at hx
    exact hx
  have hR (j : ℕ) := fastLength d q l V hV j
  have hm : (∑ z ∈ V, (1/z.2.2.lo - 1/z.2.2.hi)) = R f := nominal_mass d (q G₀) h₀.1 i l
  simp_rw [hm] at hR
  intro ε hε
  filter_upwards [currentLimit d q hg i l V hfix _ _ hA hR ε hε] with G h
  exact meanBill_le d (q G) i l hi ε h

/-- The full numerical fee estimate uses only the geometry of the plan
and the absence of real places. No assumed forecast or price law enters. -/
theorem feeGeometry (hi : Imaginary E) (hg : geometry d q) : feeEstimate d q := by
  have hc := smallLE.sum univ
    (fun i G => ∑ l, currentBill d (q G) i l)
    (fun i G => ∑ l, targetBill d (q G) i l)
    (fun i _ => smallLE.sum univ
      (fun l G => currentBill d (q G) i l)
      (fun l G => targetBill d (q G) i l)
      (fun l _ => feeLeaf d q hi hg i l))
  have h := (feeOld d q hg).add hc
  intro ε hε
  filter_upwards [h ε hε] with G ht
  rw [archFee_split]
  rwa [zero_add,targetBill_sum] at ht

theorem feeAt (hi : Imaginary E) : Fee d b := by
  exact ⟨0,fun _ _ => ⟨0,fun _ _ _ _ q hc => feeGeometry d q hi hc.2.1.1⟩⟩

theorem feeStages : EachStage (@Fee) := by
  intro K _ _ _ hi a c _ T _ _ m _ _ I J M _ _ _ D _ Z _ u _ st _ k
  exact feeAt D (st k) hi

/-- Remove exactly input 11. Calibration, Prior, Exchange and Old remain
among the hypotheses of the conditional implication. -/
theorem upward9
    (hc : calibration74) (hn : neutral88) (hr : calls89)
    (ha : EachStage (@Prior)) (hx : EachStage (@Exchange))
    (ho : EachStage (@Old))
    (hpacket : Packets) (htransport : LocalTransport) (scan : Erdos366Paper.HypothesisB) :
    Erdos366.Register.s8_5 ∧ SeriesConverges ∧ ImaginaryStableSlack 0.051 ∧
      Erdos366Paper.HypothesisA 0.051 ∧ Erdos366Paper.NoSolution := by
  exact upward10 hc hn hr ha hx ho feeStages hpacket htransport scan

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.feeLeaf
#print axioms Erdos366.Skeleton.Neutral.feeGeometry
#print axioms Erdos366.Skeleton.Neutral.feeAt
#print axioms Erdos366.Skeleton.Neutral.feeStages
#print axioms Erdos366.Skeleton.Neutral.upward9
