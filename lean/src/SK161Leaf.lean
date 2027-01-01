import SK161Aggregate
import SK161Tags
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

variable (a : Plan d G)

omit [IsGalois ℚ E] in
/-- The per-band error counts occurrences, while the prime cover
counts distinct labels. This equality uses the former convention. -/
theorem oldLeaf_formula (i : ↥d.positiveMass) (l : L) (hc : currentBands d a) :
    oldLeaf d a i l (fun _ I J => (1/I.lo - 1/I.hi) *
      (logSize J / (Module.finrank ℚ E:ℝ) - tiny 4 G)) =
    ((a.tag l).mass / a.out.mass / share d l) * R (SlotEnergy.indicator d.marked i.val l) *
      (ellMean d a l / (Module.finrank ℚ E:ℝ) - oldCount d a l * tiny 4 G) := by
  rw [oldLeaf,← nominal_mass d a hc i l,mul_assoc]
  congr 1
  rw [sum_mul,sum_div]
  refine sum_congr rfl fun z _ => ?_
  let D := (Module.finrank ℚ E:ℝ)
  let r := 1/z.2.2.lo - 1/z.2.2.hi
  have hval : ellMean d a l / D - oldCount d a l * tiny 4 G =
      (∑ α, ∑ w ∈ a.old α, if w.1 = l then logSize w.2.2 / D - tiny 4 G else 0) / a.A := by
    unfold ellMean oldCount
    rw [div_right_comm,div_mul_eq_mul_div,← sub_div]
    congr 1
    simp only [sum_div,sum_mul,← sum_sub_distrib]
    refine sum_congr rfl fun α _ => sum_congr rfl fun w _ => ?_
    split <;> simp
  change _ = r * (ellMean d a l / D - oldCount d a l * tiny 4 G)
  rw [hval,← mul_div_assoc]
  simp only [r,D,mul_sum,mul_ite,mul_zero]

omit [IsGalois ℚ E] in
theorem oldLeaf_mono (i : ↥d.positiveMass) (l : L) (f g : Gal(E/ℚ) → Band → Band → ℝ)
    (h : ∀ z ∈ a.current i, ∀ α, ∀ w ∈ a.old α, w.1 = z.1 →
      f (w.2.1*z.2.1⁻¹) z.2.2 w.2.2 ≤ g (w.2.1*z.2.1⁻¹) z.2.2 w.2.2) :
    oldLeaf d a i l f ≤ oldLeaf d a i l g := by
  have hs : 0 < share d l := by unfold share; positivity
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (sum_le_sum fun z hz => sum_le_sum fun α _ => sum_le_sum fun w hw => ?_)
    (Nat.cast_nonneg _)) (div_nonneg
      (div_nonneg (a.tag l).mass_pos.le a.out.mass_pos.le) hs.le)
  obtain ⟨hz',he⟩ := mem_filter.mp hz
  split
  · rename_i hwl
    exact h z hz' α w hw (hwl.trans he.symm)
  · exact le_rfl

omit [IsGalois ℚ E] in
theorem oldTarget (q : ∀ G : ℕ, Plan d G) (hg : geometry d q) :
    smallLE (fun G => oldTotal d (q G))
      (fun G => oldBudget d (q G) (fun _ I J => (1/I.lo - 1/I.hi) *
        (logSize J / (Module.finrank ℚ E:ℝ) - tiny 4 G))) := by
  obtain ⟨C,k,_,h⟩ := hg.1
  obtain ⟨N,hN⟩ := h.exists
  unfold oldTotal oldBudget
  refine smallLE.sum univ _ _ fun i _ => smallLE.sum univ _ _ fun l _ => ?_
  have hr : 0 ≤ R (SlotEnergy.indicator d.marked i.val l) := by
    rw [← nominal_mass d (q N) hN.1 i l]
    exact sum_nonneg fun z _ => sub_nonneg.mpr (one_div_le_one_div_of_le z.2.2.pos z.2.2.lt.le)
  intro ε he
  filter_upwards [h,oldTagLimit d q hg l _ hr ε he] with G hG hu
  rwa [oldLeaf_formula d _ i l hG.1]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.oldLeaf_formula
#print axioms Erdos366.Skeleton.Neutral.oldLeaf_mono
#print axioms Erdos366.Skeleton.Neutral.oldTarget
