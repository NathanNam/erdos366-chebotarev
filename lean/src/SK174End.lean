import SK174Apply
import SK174Budget
import SK174Split
import SK172End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

/-- Both uses of Spectral 8.9. The threshold precedes every prefix and
place. We use no estimates from the mixed or pure increment forecasts. -/
theorem bothDepths89 (b : Stage d) (t : Option S → ℝ) (U : ℝ)
    (hi : inputs d b) (hg : gaps d b 0 t) (hu : high d b t U)
    (sys : WindowPrice.System E) (q : ∀ G : ℕ, Plan d G)
    (hc : calibrated d b U sys q) : bothDepths d b t U sys q := by
  have ht := priceProfile d b t U hi.2.2.2.2.1 hi.2.2.2.2.2 hg hu t (fun _ => Or.inl rfl)
  obtain ⟨B,k,hB,hgeom⟩ := hc.2.1.1.1
  filter_upwards [hgeom, hc.2.1.2.1.1 0,
    tapBudget89 d (C := Current d) U B hu.1 hB q,
    tapBudget89 d (C := Alphabet d) U B hu.1 hB q,
    topBudget89 d, eventually_ge_atTop 1] with g hgeo hpr hX hXZ htop h1
  intro _ l hl hl'
  have hf := fun i => hX.2 i (hgeo.2.2.2.2 i)
  have hx := (abs_le.mp (hpr l hl hl').1).1
  have hz := (abs_le.mp (hpr l hl hl').2.1).1
  simp only [tiny, pow_zero, div_one] at hx hz
  constructor
  · intro p _ v
    refine applyDepth89 d (q g) (onX d) sys b.pr l v.val _ 0 (pureBasis d b.rows)
      (Sum.elim (fun _ => U) (tCoord t)) U B hu.1 hB h1 le_rfl (htop.1 p)
      hgeo.2.2.2.1 hf ?_ hX.1 ?_
    · rintro (i|i)
      · exact le_rfl
      · exact (ht.1 i).2
    · exact le_trans (by norm_num : (-2:ℝ) ≤ -1) hx
  · intro p hp v
    refine applyDepth89 d (q g) id sys b.pr l v.val _ _ (mixedRows d (localBasis d b p v))
      (localDepth d b t U p v) U B hu.1 hB h1 (by positivity) htop.2
      hgeo.2.2.2.1 hf ?_ hXZ.1 ?_
    · intro i
      unfold localDepth
      cases b.readAt i with
      | inl => exact le_rfl
      | inr j =>
        change t (block j) + w d b p v j ≤ U
        linarith only [hu.2 (block j) p hp v j, le_abs_self (w d b p v j)]
    · rw [pairError]
      have h := add_le_add hx hz
      rw [show (-1:ℝ) + -1 = -2 by norm_num] at h
      exact h

theorem reducedCalls : calls89 := by
  intro E _ _ _ _ x y _ n _ _ P S L _ _ _ d _ b hi
  filter_upwards with D
  intro t ht
  filter_upwards with U
  intro hu sys q hc
  exact bothDepths89 d b t U hi
    (fun h z hz => ⟨(ht h z hz).2.1,(ht h z hz).2⟩) hu sys q hc

example : calls89 := reducedCalls

/-- Remove only hypothesis 3 of the original seventeen. -/
theorem upward5
    (hc : calibration74) (hn : neutral88)
    (hx : EachStage (@Exchange))
    (ho : EachStage (@Old))
    (scan : Erdos366Paper.HypothesisB) :
    Erdos366.Register.s8_5 ∧ SeriesConverges ∧ ImaginaryStableSlack 0.051 ∧
      Erdos366Paper.HypothesisA 0.051 ∧ Erdos366Paper.NoSolution :=
  upward6 hc hn reducedCalls hx ho scan

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.bothDepths89
#print axioms Erdos366.Skeleton.Neutral.reducedCalls
#print axioms Erdos366.Skeleton.Neutral.upward5
