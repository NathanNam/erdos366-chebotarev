import SK172Margin

namespace Erdos366.Skeleton.Neutral
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.WindowPrice
open Erdos366.Skeleton.Calibration Erdos366.Skeleton.Depths Erdos366.LeafScale
open Global366 Global366.SlotEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

/-- Inclusion of the dilated nominal band in the actual enlarged band. -/
theorem nominalLe (l : L) (B : Band) {κ : ℝ} (hκ : 0 < κ) (G : ℕ) :
    (B.scale (share d l) (by unfold share; positivity)).scale κ hκ ≤ expanded d l B κ hκ G := by
  let δ := Real.exp (-(Real.log G)^2)
  have hd : 0 < δ := Real.exp_pos _
  have hu : 0 < share d l * κ := mul_pos (by unfold share; positivity) hκ
  rw [Band.scale_scale, Band.le_iff]
  simp only [expanded, Band.lo_scale, Band.hi_scale, mul_comm κ (share d l)]
  exact ⟨mul_le_of_le_one_right (mul_pos hu B.pos).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd.le)),
    le_mul_of_one_le_right (mul_pos hu B.hi_pos).le (Real.one_le_exp_iff.mpr hd.le)⟩

variable {v : FinPlace E} {κ : ℝ} (a : Plan d G)

/-- The sum of all full marker capacities bounds the cost of the
actual expanded windows, allowing arbitrary dependence in the packet. -/
theorem wholeWindows (α : Fin a.A) (c : Alphabet d) (T s : ℝ) (hs : 0 < s)
    (U : Labels E L) (hT : 0 ≤ T) (Z : ScaledModel v κ) :
    ((windows d a α c T s hs U).read Z).UB ⊥ (Asymptotic.const Z.U
      (∑ _j : Fin (batch G), ∑ z ∈ U, logSize (expanded d z.1 z.2.2 s hs G) *
        (a.tag z.1).mass * T)) := by
  rw [Finset.sum_comm]
  simp only [windows, Test.read_sum, map_sum]
  refine Read.UB.mono (Read.ub_finset_sup (S := fun _ => ⊥) ?_) le_rfl
    (Finset.sup_le fun _ _ => bot_le)
  intro z _
  refine Read.UB.mono (Read.ub_finset_sup (S := fun _ => ⊥) ?_) le_rfl
    (Finset.sup_le fun _ _ => bot_le)
  intro j _
  rw [mul_comm (logSize _) _,mul_assoc]
  exact markerWhole Z _ _ _ _ T hT

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.nominalLe
#print axioms Erdos366.Skeleton.Neutral.wholeWindows
