import SK348Metric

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
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Global366.GainLink.Packet Global366.GainLink
open Global366.SlotEnergy.Component
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SymStep Global366.RealLocal
variable {C B W A H η : ℝ} {m j M k : ℕ}
set_option maxHeartbeats 2400000

open Finset
variable (D Q : Inputs x y P S L n)

omit [IsGalois ℚ E] in
theorem price348 (hm : Q.marked = D.marked)
    (g : Aut E) (u : ℝ) (hu : 0 < u)
    (h : ∀ i < D.maxOrder g u, ∀ τ : E →ₐ[ℚ] ℂ,
      ‖τ (D.inputDet g u hu (i+1) (Nat.succ_pos i))‖ ≤
        ‖τ (Q.inputDet g u hu (i+1) (Nat.succ_pos i))‖) :
    Q.cost g u ≤ D.cost g u := by
  have e : Q.maxOrder g u = D.maxOrder g u := by rw [Inputs.maxOrder,Inputs.maxOrder,hm]
  rw [Inputs.cost,Inputs.cost,dite_eq_left hu,dite_eq_left hu]
  change -(∑ i ∈ range (Q.maxOrder g u), RowSystem.avgLog (Q.inputDet g u hu (i+1) (Nat.succ_pos i))) ≤
    -(∑ i ∈ range (D.maxOrder g u), RowSystem.avgLog (D.inputDet g u hu (i+1) (Nat.succ_pos i)))
  rw [e,neg_le_neg_iff]
  refine sum_le_sum fun i hi => div_le_div_of_nonneg_right (sum_le_sum fun τ _ => ?_) (by positivity)
  apply Real.log_le_log _ (h i (mem_range.mp hi) τ)
  exact norm_pos_iff.mpr ((map_ne_zero τ).mpr (D.det_nonzero _ _ hu _ _))

omit [IsGalois ℚ E] in
theorem mono348 (hm : Q.marked = D.marked) (he : Q.mesh = D.mesh)
    (h : ∀ (g : Aut E) (m : ℕ) (hx : m < D.mesh.N), ∀ i < D.maxOrder g (D.mesh.z m),
      ∀ τ : E →ₐ[ℚ] ℂ,
      ‖τ (D.inputDet g _ (D.left_pos m hx) (i+1) (Nat.succ_pos i))‖ ≤
        ‖τ (Q.inputDet g _ (D.left_pos m hx) (i+1) (Nat.succ_pos i))‖) :
    Q.defect ≤ D.defect := by
  unfold Inputs.defect
  rw [he]
  refine sum_le_sum fun g _ => sum_le_sum fun m hm' => ?_
  have h₀ := mem_range.mp hm'
  refine mul_le_mul_of_nonneg_right
    (sub_le_sub (price348 D Q hm g _ (D.left_pos m h₀) (h g m h₀)) le_rfl) ?_
  exact sub_nonneg.mpr (one_div_le_one_div_of_le (D.left_pos m h₀)
    (D.mesh.increasing.monotoneOn h₀.le h₀ (Nat.le_succ _)))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.price348
#print axioms Erdos366.Skeleton.Neutral.mono348
