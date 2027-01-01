import ExteriorSplit
import ExteriorBudget

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
open GainLink.Packet GainLink NumberField Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {K : Type} [Field K] [NumberField K] {M : ℕ} {D : Mesh}
  {l m k cap : ℕ} {X : ℝ}

variable {B : ℝ} {n : ℕ}
def Tracked (M : ℕ) (D : Mesh) (B : ℝ) (n : ℕ) (g d : Aut K) (a b : ℕ → Prof K) :=
  ∀ l < D.N, ∀ m < D.N, let z := ∑ t ∈ range n, changeAt D g d (a t) (b t) l m
    z = 0 ∨ Apart M D l m ∧ z ≤ B

def part (D : Mesh) (c : Bool) (g d : Aut K) (a b : Prof K) (l m : ℕ) :=
  coeff c D l m * changeAt D g d a b l m

theorem sum_parts (h : D.z 0 = 1) (hM : 385 ≤ (M:ℝ)) (hB : 0 ≤ B)
    (c : Bool) (g d : Aut K) (a b : ℕ → Prof K) (ht : Tracked M D B n g d a b)
    (f : ℕ → ℕ) (hf : ∀ l < D.N, f l ≤ D.N) :
    (∑ t ∈ range n, ∑ l ∈ range D.N, ∑ m ∈ range (f l),
      part D c g d (a t) (b t) l m) ≤ 384 * B / ((M:ℝ)-1) := by
  rw [sum_comm]
  refine le_trans ?_ (total_budget h hM hB)
  refine sum_le_sum fun l hl => ?_
  have hl' := mem_range.mp hl
  rw [sum_comm]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono (hf l hl'))
    (fun m hm _ => budget_nn M hl' (mem_range.mp hm) hB))
  refine sum_le_sum fun m hm => ?_
  have hm' := (mem_range.mp hm).trans_le (hf l hl')
  unfold part
  rw [← mul_sum]
  exact budget_cell hl' hm' hM hB c (sum_nonneg fun _ _ => pairLoss_nonneg _ _ _ _)
    (ht l hl' m hm')

theorem joint_bound (h : D.z 0 = 1) (hM : 385 ≤ (M:ℝ)) (hB : 0 ≤ B)
    (g d : Aut K) (a b : ℕ → Prof K) (hs : Tracked M D B n g g a b)
    (hr : Tracked M D B n g d a b) :
    (∑ t ∈ range n, (joint D g d (a t) + joint D g d (b t) -
      (joint D g d (lower (a t) (b t)) + joint D g d (upper (a t) (b t))))) ≤
      768 * B / ((M:ℝ)-1) := by
  simp only [joint_split,sum_add_distrib]
  have e := add_le_add (sum_parts h hM hB false g g a b hs id (fun _ hl => hl.le))
    (sum_parts h hM hB true g d a b hr (fun _ => D.N) (fun _ _ => le_rfl))
  rw [show 768 * B / ((M:ℝ)-1) = 384 * B / ((M:ℝ)-1) + 384 * B / ((M:ℝ)-1) by ring]
  exact e

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
#print axioms sum_parts
#print axioms joint_bound
