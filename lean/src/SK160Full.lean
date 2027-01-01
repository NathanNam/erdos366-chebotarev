import SK160Cells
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
  {P S L : Type} [Fintype P] [Fintype S] {n G : ℕ}

abbrev FeeLabel (E L : Type) [Field E] [NumberField E] := L × Gal(E/ℚ) × Band

def directFee (U : Labels E L) (r : FeeLabel E L → ℝ × ℝ) (φ : E →+* ℂ) : ℝ :=
  ((∑ z ∈ U, rawOne (r z)) - (∑ z ∈ U, ∑ w ∈ U,
    if z = w then 0 else if z.2.1 = w.2.1 then rawBetween (r z) (r w)
    else if z.2.1 = partner φ w.2.1 then rawBetween (r z) (mirror (r w)) else 0) / 2) / 2

/-- The equal-label diagonal can be restored before splitting into cells.
The reflected sum is over the entire conjugate label, with no diagonal. -/
theorem directFull (U : Labels E L) (r : FeeLabel E L → ℝ × ℝ) (φ : E →+* ℂ)
    (hi : ¬ComplexEmbedding.IsReal φ) (hr : ∀ z ∈ U, (r z).1 ≤ (r z).2) :
    directFee U r φ =
    ((∑ z ∈ U, spanCost (r z)) -
      (∑ z ∈ U,
        ((∑ w ∈ U.filter (fun w => w.2.1 = z.2.1), rawBetween (r z) (r w)) +
        (∑ w ∈ U.filter (fun w => w.2.1 = partner φ z.2.1),
          rawBetween (r z) (mirror (r w))))) / 2) / 2 := by
  unfold directFee
  refine congrArg (· / (2:ℝ)) ?_
  conv_lhs => rw [sum_div,← sum_sub_distrib]
  conv_rhs => rw [sum_div,← sum_sub_distrib]
  apply sum_congr rfl
  intro z hz
  have pair (w : FeeLabel E L) :
      (if z = w then (0:ℝ) else if z.2.1 = w.2.1 then rawBetween (r z) (r w)
       else if z.2.1 = partner φ w.2.1 then rawBetween (r z) (mirror (r w)) else 0) =
      (if w.2.1 = z.2.1 then rawBetween (r z) (r w) else 0) +
      (if w.2.1 = partner φ z.2.1 then rawBetween (r z) (mirror (r w)) else 0) -
      (if z = w then rawBetween (r z) (r z) else 0) := by
    by_cases e : z = w
    · subst w
      simp [(partner_ne hi z.2.1).symm]
    by_cases eg : z.2.1 = w.2.1
    · simp [e,eg,(partner_ne hi w.2.1).symm]
    have h : z.2.1 = partner φ w.2.1 ↔ w.2.1 = partner φ z.2.1 := by
      constructor <;> intro h <;> rw [h,partner_involutive φ _]
    simp only [e,eg,Ne.symm eg,ite_false,h,zero_add,sub_zero]
  simp_rw [pair]
  rw [sum_sub_distrib,sum_add_distrib,Finset.sum_ite_eq,ite_eq_left hz,rawSelf _ (hr z hz)]
  simp only [sum_filter,spanCost]
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.FeeLabel
#print axioms Erdos366.Skeleton.Neutral.directFee
#print axioms Erdos366.Skeleton.Neutral.directFull
