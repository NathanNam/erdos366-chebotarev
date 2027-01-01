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

/-- The gap conditions make a coordinate profile admissible for the
pure test, even when only some of the blocks have been lowered. -/
theorem priceProfile (ho : ordered d b) (hs : support d b) (hg : gaps d b 0 t)
    (hu : high d b t U) (s : Option S → ℝ)
    (hd : ∀ h, s h = t h ∨ s h = t h - ShortRows.delta d h) :
    (∀ j : Coord n S, 0 ≤ tCoord s j ∧ tCoord s j ≤ U) ∧
    (∀ i j, b.yOrd i < b.yOrd j → tCoord s j ≤ tCoord s i) := by
  obtain ⟨p,hp⟩ := hs.1
  have hv : (∑ v : PPlace E p.val, v.place.weight) ≠ 0 := by
    rw [sum_weights]
    exact one_ne_zero
  obtain ⟨v,_,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
  have step (h : Option S) : 0 ≤ ShortRows.delta d h :=
    div_nonneg (Component.Splice.Cross.nonneg_R _) (by positivity)
  have upper (h : Option S) : s h ≤ t h := by
    rcases hd h with e | e
    · exact e.le
    · exact e.le.trans (sub_le_self _ (step h))
  have lower (i : Coord n S) (z : ℝ)
      (hz : z = 0 ∨ ∃ k, d.form.priority (block i) < d.form.priority k ∧ z = t k) :
      z ≤ s (block i) := by
    have hh := hg (block i) z hz
    rcases hd (block i) with e | e
    · linarith only [hh.2.1,e]
    · linarith only [e,hh.2.2 p hp v i (block i),step (block i),abs_nonneg (w d b p v i)]
  constructor
  · intro j
    refine ⟨lower j 0 (Or.inl rfl),(upper _).trans ?_⟩
    linarith only [hu.2 (block j) p hp v j,abs_nonneg (w d b p v j)]
  · intro i j hij
    rcases colEarlier d b ho i j hij with h | h
    · exact (upper _).trans (lower i _ (Or.inr ⟨block j,h,rfl⟩))
    · exact (congrArg s h.symm).le

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.priceProfile
