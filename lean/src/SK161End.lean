import SK161Integrate
import SK161Leaf
import SK161Local
import SK161Vanish
import SK161Empty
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

/-- All aggregation, uniformity and error control in the old estimate.
Only the singleton density estimate and the placewise test remain. -/
theorem oldEstimate_of_local (h : Erdos366.Skeleton.Prime.Spectral96) (hi : Imaginary E)
    (sys : WindowPrice.System E) (q : ∀ G : ℕ, Plan d G)
    (hg : geometry d q) (hl : oldLocalTail d b sys q) : oldEstimate d b sys q := by
  apply (oldEstimate_iff d b q sys hg).mpr
  intro ε he
  filter_upwards [oldTarget d q hg ε he,old_pairs d h hi q hg,
    oldLocal_all d b sys q hg hl,eventually_gt_atTop 0] with G ht hp hu hG
  refine ht.trans (add_le_add ?_ le_rfl)
  let f := fun (_ : Gal(E/ℚ)) (I J : Band) =>
    (1/I.lo-1/I.hi)*(logSize J / (Module.finrank ℚ E:ℝ)-tiny 4 G)
  let g := fun (σ : Gal(E/ℚ)) (I J : Band) =>
    ∑ p ∈ large d (q G), oldPair (q G).κ₀ σ I J p
  have H : oldBudget d (q G) f ≤ oldBudget d (q G) g :=
    sum_le_sum fun i _ => sum_le_sum fun l _ => oldLeaf_mono d (q G) i l f g (hp i)
  refine H.trans ?_
  rw [← prefix_const hG (oldBudget d (q G) g)]
  exact prefix_le_of_all hu

theorem oldAt_of_local (h : Erdos366.Skeleton.Prime.Spectral96) (hi : Imaginary E)
    (hl : OldLocal d b) : Old d b := by
  obtain ⟨D,hD⟩ := hl
  refine ⟨D,fun t ht => ?_⟩
  obtain ⟨u,hu⟩ := hD t ht
  exact ⟨u,fun U hU hhi sys q hc =>
    oldEstimate_of_local d b h hi sys q hc.2.1.1 (hu U hU hhi sys q hc)⟩

theorem oldStages_of_local (h : Erdos366.Skeleton.Prime.Spectral96)
    (hl : EachStage (@OldLocal)) : EachStage (@Old) := by
  intro K _ _ _ hi a c hn T hw hs m hm he I J M _ _ _ D hd Z hz u hp st hr k
  exact oldAt_of_local D (st k) h hi
    (hl K hi a c hn T hw hs m hm he I J M D hd Z hz u hp st hr k)

/-- Alternative sufficient chain, with two explicit open inputs replacing
the single Old premise. No change to upward9 or its nine-premise count. -/
theorem upwardOld
    (hc : calibration74) (hn : neutral88) (hr : calls89)
    (ha : EachStage (@Prior)) (hx : EachStage (@Exchange))
    (hd : Erdos366.Skeleton.Prime.Spectral96) (hl : EachStage (@OldLocal))
    (hpacket : Packets) (htransport : LocalTransport) (scan : Erdos366Paper.HypothesisB) :
    Erdos366.Register.s8_5 ∧ SeriesConverges ∧ ImaginaryStableSlack 0.051 ∧
      Erdos366Paper.HypothesisA 0.051 ∧ Erdos366Paper.NoSolution := by
  exact upward9 hc hn hr ha hx (oldStages_of_local hd hl) hpacket htransport scan

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.oldEstimate_of_local
#print axioms Erdos366.Skeleton.Neutral.oldAt_of_local
#print axioms Erdos366.Skeleton.Neutral.oldStages_of_local
#print axioms Erdos366.Skeleton.Neutral.upwardOld
