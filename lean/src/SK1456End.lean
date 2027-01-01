import SK1455End
import SK800End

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


open Finset Erdos366.Register
variable {k M N : ℕ}

def quota1456 (k M i : ℕ) := (k-1)/M*i + min i ((k-1)%M+1)
def size1456 (k M : ℕ) (i : Fin (min M k)) :=
  quota1456 k M (i.val+1) - quota1456 k M i.val

theorem ceil1456 (hk : 0 < k) (hM : 0 < M) :
    (k+M-1)/M = (k-1)/M + 1 := by
  have h := Nat.div_add_mod' (k-1) M
  have h' := Nat.mod_lt (k-1) hM
  apply Nat.div_eq_of_lt_le <;> simp only [Nat.add_mul,one_mul] <;> omega

theorem top1456 (hk : 0 < k) (hM : 0 < M) : quota1456 k M (min M k) = k := by
  unfold quota1456
  rcases le_or_gt M k with h | h
  · have he := Nat.div_add_mod' (k-1) M
    have hr := Nat.mod_lt (k-1) hM
    rw [min_eq_left h]
    omega
  rw [min_eq_right h.le, Nat.div_eq_of_lt (show k-1 < M by omega),
    Nat.mod_eq_of_lt (show k-1 < M by omega), zero_mul]
  omega

theorem sizes1456 (i : Fin (min M k)) : size1456 k M i =
    (k-1)/M + if i.val < (k-1)%M+1 then 1 else 0 := by
  unfold size1456 quota1456
  rw [Nat.mul_succ]
  generalize (k-1)/M = q
  generalize (k-1)%M = e
  split <;> omega

theorem counts1456 (hk : 0 < k) (hM : 0 < M) (hkN : k ≤ N) :
    (∀ i, 0 < size1456 k M i) ∧ (∀ i j, size1456 k M i ≤ size1456 k M j + 1) ∧
    (∃ i, size1456 k M i = (k+M-1)/M) ∧ (k+M-1)/M - 1 = (k-1)/M ∧
    (∀ i, size1456 k M i - 1 ≤ (k-1)/M) ∧ (k-1)/M ≤ (N-1)/M := by
  rw [ceil1456 hk hM]
  refine ⟨?_,?_,⟨⟨0,by omega⟩,?_⟩,Nat.add_sub_cancel _ _,?_,Nat.div_le_div_right (by omega)⟩
  · intro i
    rw [sizes1456]
    have he := Nat.div_add_mod' (k-1) M
    by_cases h : (k-1)/M = 0
    · rw [h,zero_mul] at he
      split <;> omega
    exact lt_of_lt_of_le (Nat.pos_of_ne_zero h) (Nat.le_add_right _ _)
  · intro i j
    rw [sizes1456,sizes1456]
    split <;> split <;> omega
  · simp [sizes1456]
  · intro i
    rw [sizes1456]
    generalize (k-1)/M = q
    split <;> omega

theorem real1456 (hk : 0 < k) (hM : 0 < M) (hkN : k ≤ N) (j : Fin (min M k)) :
    0 ≤ (size1456 k M j:ℝ) - 1 ∧ (size1456 k M j:ℝ) - 1 ≤ (((N-1)/M : ℕ):ℝ) := by
  obtain ⟨hp,_,_,_,hs,hb⟩ := counts1456 hk hM hkN
  constructor
  · apply sub_nonneg.mpr
    exact_mod_cast (show 1 ≤ size1456 k M j from hp j)
  · apply sub_le_iff_le_add.mpr
    exact_mod_cast (show size1456 k M j ≤ (N-1)/M+1 by have := (hs j).trans hb; omega)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.quota1456
#print axioms Erdos366.Skeleton.Neutral.size1456
#print axioms Erdos366.Skeleton.Neutral.ceil1456
#print axioms Erdos366.Skeleton.Neutral.top1456
#print axioms Erdos366.Skeleton.Neutral.sizes1456
#print axioms Erdos366.Skeleton.Neutral.counts1456
#print axioms Erdos366.Skeleton.Neutral.real1456
