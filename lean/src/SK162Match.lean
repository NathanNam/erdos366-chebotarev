import SK162Int
import SK162Bill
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
open OAI.NumberTheory.Beal.Profile OAI.NumberTheory.Beal.SpectralBound OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Cone
set_option maxHeartbeats 7600000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
  (b : Stage d) (t : Option S → ℝ) (U : ℝ)
attribute [local instance] Erdos366.Columns.library_profiles

variable (a : Plan d G) (p : Nat.Primes) (v : PPlace E p.val)
  (Z : ScaledModel v.val a.κ₀) (α : Fin a.A) (j : Current d)
  (k : Fin (batch G)) (z w : L × Gal(E/ℚ) × Band)

/-- Only intervals on this leaf with the unique matching current label
can supply any part of the old marker. -/
def markerMatches : Labels E L :=
  ((now d a (onX d j)).filter (fun z => z.1 = w.1)).filter
    (fun z => frob v.val = w.2.1 * z.2.1⁻¹)

omit [IsGalois ℚ E] in
theorem marker_active (hz : z ∈ now d a (onX d j)) :
    ∃ i : ↥d.positiveMass, j = Sum.inl (Sum.inl i) ∧ z ∈ a.current i := by
  rcases j with (i|x)|y
  · exact ⟨i,rfl,hz⟩
  · exact False.elim (notMem_empty z hz)
  · exact False.elim (notMem_empty z hz)

omit [IsGalois ℚ E] in
theorem marker_match (hz : z ∈ markerMatches d a p v j w) :
    z ∈ now d a (onX d j) ∧ z.1 = w.1 ∧ frob v.val * z.2.1 = w.2.1 := by
  obtain ⟨hh,he⟩ := mem_filter.mp hz
  exact ⟨(mem_filter.mp hh).1,(mem_filter.mp hh).2,by rw [he,inv_mul_cancel_right]⟩

omit [IsGalois ℚ E] in
theorem markerRebate_eq :
    markerRebate d a p v j w = (a.tag w.1).mass *
      ∑ z ∈ markerMatches d a p v j w, markerAmount (share d z.1) a.κ₀ z.2.2 w.2.2 p := by
  rw [markerRebate,sum_div,markerMatches]
  conv_rhs => rw [sum_filter]
  congr 1
  refine sum_congr rfl fun z hz => ?_
  rw [oldPairAt,(mem_filter.mp hz).2]
  split
  · exact (markerAmount_eq (by unfold share; positivity) a.pos _ _ _).symm
  · exact zero_div _

omit [IsGalois ℚ E] in
/-- The current-band disjointness clause is required only after selecting
one leaf and one label. We impose no separation on different labels. -/
theorem marker_unique (hc : currentBands d a)
    {z z' : L × Gal(E/ℚ) × Band}
    (hz : z ∈ markerMatches d a p v j w) (hz' : z' ∈ markerMatches d a p v j w)
    (r : ℝ) (h : markerProfile (share d z.1) a.κ₀ z.2.2 w.2.2 p r ≠ 0)
    (h' : markerProfile (share d z'.1) a.κ₀ z'.2.2 w.2.2 p r ≠ 0) : z = z' := by
  obtain ⟨hz₀,hl,hg⟩ := marker_match d a p v j z w hz
  obtain ⟨hz₁,hl',hg'⟩ := marker_match d a p v j z' w hz'
  obtain ⟨i,rfl,hi⟩ := marker_active d a j z hz₀
  change z' ∈ a.current i at hz₁
  have he := mul_left_cancel (hg.trans hg'.symm)
  rcases z with ⟨l,g,I⟩
  rcases z' with ⟨l',g',I'⟩
  change g = g' at he
  have hel : l = l' := hl.trans hl'.symm
  subst g' l'
  unfold markerProfile at h h'
  split at h
  · rename_i hh
    split at h'
    · rename_i hh'
      rw [current_same d a hc i l g hi hz₁ hh.2 hh'.2]
    · exact False.elim (h' rfl)
  · exact False.elim (h rfl)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.markerMatches
#print axioms Erdos366.Skeleton.Neutral.marker_active
#print axioms Erdos366.Skeleton.Neutral.marker_match
#print axioms Erdos366.Skeleton.Neutral.markerRebate_eq
#print axioms Erdos366.Skeleton.Neutral.marker_unique
