import SK162End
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


/-- Only the one-sided interval estimate actually consumed by the old
marker argument. For fixed E, the threshold must precede all three
choices σ, x and y. There is no upper cutoff on y. -/
def OldIntervals : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], Imaginary K →
    ∀ᶠ G : ℕ in atTop, ∀ (σ : Gal(K/ℚ)) (x y : ℝ),
      Real.exp ((G:ℝ)/2) ≤ x → x ≤ y →
      Real.log (y/x) / (Module.finrank ℚ K:ℝ) - tiny 4 G ≤
        Erdos366.Skeleton.Prime.intervalSum {σ} (Set.Icc x y)

theorem oldIntervals_of_density (h : Erdos366.Skeleton.Prime.Spectral96) :
    OldIntervals := by
  intro K _ _ _ hi
  exact old_density h hi

/-- A single threshold works for all bands and all labels, although
the old bands and rational primes vary with the index. -/
theorem old_pairs_intervals (h : OldIntervals) (hi : Imaginary E)
    (q : ∀ G : ℕ, Plan d G) (hg : geometry d q) :
    ∀ᶠ G : ℕ in atTop, ∀ i : ↥d.positiveMass, ∀ z ∈ (q G).current i,
      ∀ α, ∀ w ∈ (q G).old α, w.1 = z.1 →
      (1/z.2.2.lo - 1/z.2.2.hi) *
        (logSize w.2.2 / (Module.finrank ℚ E:ℝ) - tiny 4 G) ≤
      ∑ p ∈ large d (q G), oldPair (q G).κ₀ (w.2.1 * z.2.1⁻¹) z.2.2 w.2.2 p := by
  filter_upwards [old_clearance d q hg,h E hi] with G he hd
  intro i z hz α w hw hwz
  refine old_interval _ _ (q G).pos _ _ _ ?_ (he i z hz α w hw hwz) (hd _)
  intro p hp
  refine mem_biUnion.mpr ⟨α,mem_univ _,mem_biUnion.mpr ⟨w,hw,
    mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨z,hz,?_⟩⟩⟩⟩
  rwa [ite_eq_left hwz]


theorem oldEstimate_of_intervals (h : OldIntervals) (hi : Imaginary E)
    (sys : WindowPrice.System E) (q : ∀ G : ℕ, Plan d G)
    (hg : geometry d q) (hl : oldLocalTail d b sys q) : oldEstimate d b sys q := by
  apply (oldEstimate_iff d b q sys hg).mpr
  intro ε he
  filter_upwards [oldTarget d q hg ε he,old_pairs_intervals d h hi q hg,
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


theorem oldStages_of_intervals (h : OldIntervals) : EachStage (@Old) := by
  intro K _ _ _ hi a c hn T hw hs m hm he I J M _ _ _ D hd Z hz u hp st hr k
  obtain ⟨B,hB⟩ := oldLocalStage D (st k)
  refine ⟨B,fun t ht => ?_⟩
  obtain ⟨r,hr'⟩ := hB t ht
  exact ⟨r,fun U hU hhi sys q hc =>
    oldEstimate_of_intervals D (st k) h hi sys q hc.2.1.1 (hr' U hU hhi sys q hc)⟩

theorem upwardIntervals
    (hc : calibration74) (hn : neutral88) (hr : calls89)
    (ha : EachStage (@Prior)) (hx : EachStage (@Exchange))
    (hd : OldIntervals)
    (hpacket : Packets) (htransport : LocalTransport) (scan : Erdos366Paper.HypothesisB) :
    Erdos366.Register.s8_5 ∧ SeriesConverges ∧ ImaginaryStableSlack 0.051 ∧
      Erdos366Paper.HypothesisA 0.051 ∧ Erdos366Paper.NoSolution := by
  exact upward9 hc hn hr ha hx (oldStages_of_intervals hd) hpacket htransport scan

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.OldIntervals
#print axioms Erdos366.Skeleton.Neutral.oldIntervals_of_density
#print axioms Erdos366.Skeleton.Neutral.old_pairs_intervals
#print axioms Erdos366.Skeleton.Neutral.oldEstimate_of_intervals
#print axioms Erdos366.Skeleton.Neutral.oldStages_of_intervals
#print axioms Erdos366.Skeleton.Neutral.upwardIntervals
