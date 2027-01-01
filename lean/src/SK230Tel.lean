import SK228End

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


open scoped BigOperators

/-- Shift the prefix list by k and cancel its interior. The formula is
valid even when the two boundary intervals overlap or the list is empty. -/
theorem boundary230 (G k : ℕ) (f : ℕ → ℝ) :
    prefixMean G (fun l => f (l+k) - f l) =
      (∑ i ∈ Finset.range k, (f (G^40 + (i+1)) - f (i+1))) / (G : ℝ)^40 := by
  have h := Finset.sum_range_add (fun i => f (i+1)) k (G^40)
  rw [Nat.add_comm k (G^40), Finset.sum_range_add] at h
  unfold prefixMean
  rw [Fin.sum_univ_eq_sum_range (fun i => f (i+1+k) - f (i+1)) (G^40)]
  congr 1
  have hi (i : ℕ) : i+1+k = k+i+1 := by omega
  simp only [hi, ← Nat.add_assoc, Finset.sum_sub_distrib]
  linarith only [h]

/-- No bounds are needed on any entries except the two ends. -/
theorem telescope230 (G k : ℕ) (f : ℕ → ℝ) (B : ℝ)
    (hf : ∀ i : ℕ, 1 ≤ i → i ≤ k → |f i| ≤ B ∧ |f (G^40+i)| ≤ B) :
    |prefixMean G (fun l => f (l+k) - f l)| ≤ (2*k*B)/(G:ℝ)^40 := by
  rw [boundary230, abs_div, abs_of_nonneg (by positivity : 0 ≤ (G : ℝ)^40)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range k, (B+B) := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨ha,hb⟩ := hf (i+1) (Nat.succ_pos i) (Finset.mem_range.mp hi)
      exact (abs_sub _ _).trans (add_le_add hb ha)
    _ = 2*k*B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.boundary230
#print axioms Erdos366.Skeleton.Neutral.telescope230
