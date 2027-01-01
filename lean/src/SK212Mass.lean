import SK187Factor
import SK158Count
import SK158Integral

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


open Global366.GainLink.Packet Global366.GainLink Global366.RealLocal
/-- Layer counting with an arbitrary real logarithmic weight. -/
theorem weighted212 (r m : ℕ) (hr : r ≤ m) (c : ℝ) :
    (∑ a : Fin m, if a.val + 1 ≤ r then c else 0) = (r:ℝ) * c := by
  have h : (((∑ a : Fin m, if a.val + 1 ≤ r then (1:ℕ) else 0) : ℕ) : ℝ) = r :=
    congrArg Nat.cast (level_sum m r hr)
  rw [← h, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by split <;> simp

omit [IsGalois ℚ E] in
theorem order212 (i : P) (g : Gal(E/ℚ)) (u : ℝ) :
    counts d.marked i g u ≤ Fintype.card L := by
  rw [counts]
  calc
    _ ≤ ∑ _ : L, (1:ℕ) := Finset.sum_le_sum fun l _ => by
      unfold SlotEnergy.indicator
      split <;> simp
    _ = _ := by simp

omit [IsGalois ℚ E] in
/-- Active letters counted on each last-pivot layer, before using
the reading matrix. The layer set can be empty. -/
theorem levels212 (g : Gal(E/ℚ)) (u c : ℝ) :
    (∑ a : Fin (Fintype.card L),
      (((Finset.univ.filter (fun i : ↥d.positiveMass =>
        a.val + 1 ≤ counts d.marked i.val g u)).card : ℝ) * c)) =
      ∑ i : ↥d.positiveMass, (counts d.marked i.val g u : ℝ) * c := by
  simp_rw [← weighted212 _ _ (order212 d _ g u) c]
  rw [Finset.sum_comm (s := (Finset.univ : Finset ↥d.positiveMass))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]

omit [IsGalois ℚ E] in
theorem scaled212 :
    (Module.finrank ℚ E : ℝ) * (∑ i : Padded d, scaledMass d i) =
      ∑ i : ↥d.positiveMass, B (counts d.marked i.val) := by
  have h : (Module.finrank ℚ E : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos.ne')
  simp only [Fintype.sum_sum_type,scaledMass,Sum.elim_inl,Sum.elim_inr,
    Finset.sum_const_zero,add_zero,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_div_cancel₀ _ h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.weighted212
#print axioms Erdos366.Skeleton.Neutral.order212
#print axioms Erdos366.Skeleton.Neutral.levels212
#print axioms Erdos366.Skeleton.Neutral.scaled212
