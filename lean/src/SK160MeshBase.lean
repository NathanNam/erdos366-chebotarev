import SK159End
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

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

variable (p : Plan d G) (hp : currentBands d p)
  (i : ↥d.positiveMass) (l : L) (g : Gal(E/ℚ))

include hp in
/-- Strict separation makes the upper endpoint inactive. -/
theorem current_hi_off {I : Band} (hI : (l,g,I) ∈ p.current i) :
    ¬d.marked i.val l g I.hi := by
  intro ha
  obtain ⟨J,hJ,hj⟩ := ((hp i l g).1 I.hi I.hi_pos).mp ha
  by_cases he : I = J
  · subst J
    exact (lt_irrefl _ hj.2)
  rcases (hp i l g).2 I J hI hJ he with h | h
  · exact h.not_ge hj.1
  · exact h.not_ge ((I.lt.trans hj.2).le)

include hp in
theorem current_same {I J : Band} (hI : (l,g,I) ∈ p.current i)
    (hJ : (l,g,J) ∈ p.current i) {u : ℝ} (hu : u ∈ I) (hv : u ∈ J) : I = J := by
  by_contra h
  rcases (hp i l g).2 I J hI hJ h with hlt|hlt
  · exact hlt.not_ge (hv.1.trans hu.2.le)
  · exact hlt.not_ge (hu.1.trans hv.2.le)

include hp in
/-- A marked interval is contained in the band covering its left endpoint. -/
theorem current_cover (I : Band) (h : ∀ u ∈ I, d.marked i.val l g u) :
    ∃ J : Band, (l,g,J) ∈ p.current i ∧ I ≤ J := by
  obtain ⟨J,hJ,hj⟩ := ((hp i l g).1 I.lo I.pos).mp (h I.lo I.lo_mem)
  refine ⟨J,hJ,Band.le_iff.mpr ⟨hj.1,?_⟩⟩
  by_contra! hc
  exact current_hi_off d p hp i l g hJ (h J.hi ⟨hj.2.le,hc⟩)

variable {G' : ℕ} (q : Plan d G') (hq : currentBands d q)

include hp hq in
private theorem meshSubset : p.current i ⊆ q.current i := by
  rintro ⟨s,a,I⟩ hI
  obtain ⟨J,hJ,hij⟩ := current_cover d q hq i s a I fun u hu =>
    ((hp i s a).1 u (I.mem_pos hu)).mpr ⟨I,hI,hu⟩
  obtain ⟨K,hK,hjk⟩ := current_cover d p hp i s a J fun u hu =>
    ((hq i s a).1 u (J.mem_pos hu)).mpr ⟨J,hJ,hu⟩
  have he := current_same d p hp i s a hI hK I.lo_mem
    (show I.lo ∈ K from (hij.trans hjk) I.lo_mem)
  subst K
  rwa [le_antisymm hij hjk]

/-- The nominal lists are constant even for different batch sizes. -/
theorem current_unique (p : Plan d G) (q : Plan d G') (hp : currentBands d p)
    (hq : currentBands d q) (i : ↥d.positiveMass) :
    p.current i = q.current i :=
  Finset.Subset.antisymm (meshSubset d p hp i q hq) (meshSubset d q hq i p hp)

theorem current_by_label (f : L × Gal(E/ℚ) × Band → ℝ) :
    (∑ z ∈ (p.current i).filter (fun z => z.1 = l), f z) =
    ∑ a : Gal(E/ℚ), ∑ z ∈ (p.current i).filter (fun z => z.1 = l ∧ z.2.1 = a), f z := by
  simp_rw [Finset.sum_filter]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : z.1 = l <;> simp [h]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.current_hi_off
#print axioms Erdos366.Skeleton.Neutral.current_same
#print axioms Erdos366.Skeleton.Neutral.current_cover
#print axioms Erdos366.Skeleton.Neutral.current_unique
#print axioms Erdos366.Skeleton.Neutral.current_by_label
