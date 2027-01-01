import SK162Marker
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

private theorem marker_intersection_integral (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∫ r, (Set.Ico a b).indicator (fun r => x / r) r ∂logHaar) =
      x * max (1/a - 1/b) 0 := by
  rw [integral_indicator measurableSet_Ico]
  by_cases h : a < b
  · let D : Band := ⟨a,b,ha,h⟩
    rw [max_eq_left (sub_nonneg.mpr (one_div_le_one_div_of_le ha h.le))]
    simp only [div_eq_mul_inv x]
    rw [integral_const_mul]
    exact congrArg (x * ·) D.integral_inv
  · rw [Set.Ico_eq_empty_of_le (le_of_not_gt h),setIntegral_empty,
      max_eq_right (sub_nonpos.mpr (one_div_le_one_div_of_le hb (le_of_not_gt h))),mul_zero]

private theorem marker_reciprocal_extrema {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    t / max a b = min (t/a) (t/b) ∧ t / min a b = max (t/a) (t/b) := by
  rcases le_total a b with h|h
  · have he := div_le_div_of_nonneg_left ht.le ha h
    rw [max_eq_right h,min_eq_left h,min_eq_right he,max_eq_left he]
    exact ⟨rfl,rfl⟩
  · have he := div_le_div_of_nonneg_left ht.le hb h
    rw [max_eq_left h,min_eq_right h,min_eq_left he,max_eq_right he]
    exact ⟨rfl,rfl⟩

/-- Transfer one old-frequency saving to the reciprocal current coordinate.
The open and closed upper endpoints give the same mass, including when
the intervals meet only at an endpoint. -/
theorem markerAmount_eq {c κ : ℝ} (hc : 0 < c) (hk : 0 < κ) (I J : Band) (p : Nat.Primes) :
    markerAmount c κ I J p =
      (∫ u in Set.Icc (1/I.hi) (1/I.lo),
        {w : ℝ | (p.val:ℝ) ∈ Set.Icc (J.lo*w/κ) (J.hi*w/κ)}.indicator
          (fun _ => Real.log p.val / (p.val:ℝ)) u) / c := by
  let t := c * κ * p.val
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  have ht : 0 < t := by unfold t; positivity
  let a := max (I.lo*t) (J.lo*c)
  let b := min (I.hi*t) (J.hi*c)
  have ha : 0 < a := lt_max_of_lt_left (mul_pos I.pos ht)
  have hb : 0 < b := lt_min (mul_pos I.hi_pos ht) (mul_pos J.hi_pos hc)
  have hleft : markerProfile c κ I J p =
      (Set.Ico a b).indicator (fun r => κ * Real.log p.val / r) := by
    funext r
    have he : r ∈ Set.Ico a b ↔ r/c ∈ J ∧ r/t ∈ I := by
      rw [Set.mem_Ico,max_le_iff,lt_min_iff,Band.mem_iff,Band.mem_iff,
        le_div_iff₀ hc,div_lt_iff₀ hc,le_div_iff₀ ht,div_lt_iff₀ ht]
      tauto
    simp only [Set.indicator_apply,he,markerProfile,t]
  have hright : {w : ℝ | (p.val:ℝ) ∈ Set.Icc (J.lo*w/κ) (J.hi*w/κ)} =
      Set.Icc (p.val*κ/J.hi) (p.val*κ/J.lo) := by
    ext w
    rw [Set.mem_ofPred_eq,Set.mem_Icc,Set.mem_Icc,div_le_iff₀ hk,le_div_iff₀ hk,
      div_le_iff₀ J.hi_pos,le_div_iff₀ J.pos,mul_comm w J.hi,mul_comm w J.lo,and_comm]
  have hA : t/a = min (1/I.lo) (p.val*κ/J.lo) := by
    refine (marker_reciprocal_extrema (mul_pos I.pos ht) (mul_pos J.pos hc) ht).1.trans ?_
    have := I.pos
    have := J.pos
    congr 1 <;> unfold t <;> field_simp
  have hB : t/b = max (1/I.hi) (p.val*κ/J.hi) := by
    refine (marker_reciprocal_extrema (mul_pos I.hi_pos ht) (mul_pos J.hi_pos hc) ht).2.trans ?_
    have := I.hi_pos
    have := J.hi_pos
    congr 1 <;> unfold t <;> field_simp
  rw [markerAmount,hleft,marker_intersection_integral _ _ _ ha hb,hright,
      setIntegral_indicator measurableSet_Icc,Set.Icc_inter_Icc,setIntegral_const,
      Real.volume_real_Icc,smul_eq_mul,← hA,← hB,
      show max (t/a-t/b) 0 = t * max (1/a-1/b) 0 by
        rw [mul_max_of_nonneg _ _ ht.le,mul_sub,mul_zero,mul_one_div,mul_one_div]]
  unfold t
  field_simp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.markerAmount_eq
