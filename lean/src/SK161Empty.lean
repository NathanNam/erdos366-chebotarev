import SK160End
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

/-- Includes either empty list and permits two nonempty lists supported
on disjoint leaves. -/
def oldSeparate (a : Plan d G) : Prop :=
  ∀ i : ↥d.positiveMass, ∀ z ∈ a.current i, ∀ α, ∀ w ∈ a.old α, w.1 ≠ z.1

omit [IsGalois ℚ E] in
theorem oldSeparate_zero (a : Plan d G) (hc : currentBands d a) (hs : oldSeparate d a) :
    large d a = ∅ ∧ oldTotal d a = 0 := by
  constructor
  · refine eq_empty_iff_forall_notMem.mpr fun p h => ?_
    obtain ⟨α,_,h⟩ := mem_biUnion.mp h
    obtain ⟨w,hw,h⟩ := mem_biUnion.mp h
    obtain ⟨i,_,h⟩ := mem_biUnion.mp h
    obtain ⟨z,hz,h⟩ := mem_biUnion.mp h
    simp [hs i z hz α w hw] at h
  · refine sum_eq_zero fun i _ => sum_eq_zero fun l _ => ?_
    rw [← nominal_mass d a hc i l]
    by_cases h : ((a.current i).filter (fun z => z.1 = l)).Nonempty
    · obtain ⟨z,hz⟩ := h
      obtain ⟨hz,he⟩ := mem_filter.mp hz
      have h0 : ellMean d a l = 0 := by
        unfold ellMean
        rw [sum_eq_zero,zero_div]
        intro α _
        exact sum_eq_zero fun w hw => ite_eq_right (fun h => hs i z hz α w hw (h.trans he.symm))
      rw [h0,mul_zero,zero_div]
    · rw [not_nonempty_iff_eq_empty.mp h,sum_empty,zero_mul,zero_div]

/-- Spectral 13192, extended to disjoint leaf supports. No Frobenius or
price hypothesis is needed for this case, even with varying supports. -/
theorem oldEstimate_separate (sys : WindowPrice.System E)
    (q : ∀ G : ℕ, Plan d G)
    (h : ∀ᶠ G : ℕ in atTop, currentBands d (q G) ∧ oldSeparate d (q G)) :
    oldEstimate d b sys q := by
  apply smallLE.of_le
  filter_upwards [h] with G hG
  obtain ⟨hp,ht⟩ := oldSeparate_zero d _ hG.1 hG.2
  simp [hp,ht,prefixMean,weighted]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.oldSeparate
#print axioms Erdos366.Skeleton.Neutral.oldSeparate_zero
#print axioms Erdos366.Skeleton.Neutral.oldEstimate_separate
