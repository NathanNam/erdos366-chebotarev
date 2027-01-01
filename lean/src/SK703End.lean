import SK702End
import SK701End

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


open Matrix
variable {D L : Type} [Field L] [DecidableEq D] [Fintype D]
    (v : AbsoluteValue L ℝ) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (l : D → ℝ) (hu : IsNonarchimedean v)
set_option maxHeartbeats 4800000
set_option maxRecDepth 13000

structure pair703 (r : ℝ) (l : D → ℝ) (A B : Matrix D D L) : Prop where
  pos : tri701 v r l A
  neg : tri701 v r l B
  mul : A * B = 1
  rev : B * A = 1

include hr in
theorem base703 : pair703 v r l 1 1 :=
  ⟨one701 v hr l,one701 v hr l,one_mul _,one_mul _⟩

include hr hr' hu in
theorem mul703 {A B C E : Matrix D D L}
    (h : pair703 v r l A B) (k : pair703 v r l C E) :
    pair703 v r l (A*C) (E*B) := by
  refine ⟨triMul701 v hr hr' l hu h.pos k.pos,
    triMul701 v hr hr' l hu k.neg h.neg,?_,?_⟩
  · rw [mul_assoc,← mul_assoc C,k.mul,one_mul,h.mul]
  · rw [mul_assoc,← mul_assoc B,h.rev,one_mul,k.rev]

theorem square703 (A : Matrix D D L) (hz : A*A = 0)
    (ha : small701 v r A) (ho : ∀ i j, A i j ≠ 0 → l i < l j) :
    pair703 v r l (1+A) (1-A) := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold tri701
    rw [add_sub_cancel_left]
    exact ⟨ha,ho⟩
  · unfold tri701
    rw [sub_right_comm,sub_self,zero_sub]
    refine ⟨?_,?_⟩
    · intro i j
      rw [Matrix.neg_apply,v.map_neg]
      exact ha i j
    · intro i j h
      rw [Matrix.neg_apply,neg_ne_zero] at h
      exact ho i j h
  · rw [add_mul,mul_sub A,one_mul,mul_one,hz,sub_zero,sub_add_cancel]
  · rw [sub_mul,mul_add A,one_mul,mul_one,hz,add_zero,add_sub_cancel_right]

theorem factors703 (M : Matrix D D L) (p : D) (h₀ : 0 ≤ r)
    (ho : ∀ i, i ≠ p → M i p ≠ 0 ∨ M p i ≠ 0 → l p < l i)
    (hrat : ∀ i, i ≠ p → v (M i p / M p p) ≤ r ∧ v (M p i / M p p) ≤ r) :
    pair703 v r (-l) (1+col702 M p) (1-col702 M p) ∧
      pair703 v r l (1+row702 M p) (1-row702 M p) := by
  refine ⟨square703 v (-l) _ (sq702 M p).1 ?_ ?_,
    square703 v l _ (sq702 M p).2 ?_ ?_⟩
  · intro i j
    rw [col702]
    split
    · rename_i h
      exact (hrat i h.2).1
    · rw [map_zero]
      exact h₀
  · intro i j h
    rw [col702] at h
    split at h
    · rename_i ht
      rw [ht.1,Pi.neg_apply,Pi.neg_apply,neg_lt_neg_iff]
      exact ho i ht.2 (.inl (fun he => h (by rw [he,zero_div])))
    · exact (h rfl).elim
  · intro i j
    rw [row702]
    split
    · rename_i h
      exact (hrat j h.2).2
    · rw [map_zero]
      exact h₀
  · intro i j h
    rw [row702] at h
    split at h
    · rename_i ht
      rw [ht.1]
      exact ho j ht.2 (.inr (fun he => h (by rw [he,zero_div])))
    · exact (h rfl).elim

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pair703
#print axioms Erdos366.Skeleton.Neutral.base703
#print axioms Erdos366.Skeleton.Neutral.mul703
#print axioms Erdos366.Skeleton.Neutral.square703
#print axioms Erdos366.Skeleton.Neutral.factors703
