import SK694End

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


open Matrix Finset
variable {D L : Type} [Field L] [DecidableEq D] (v : AbsoluteValue L ℝ)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (l : D → ℝ)
set_option maxHeartbeats 4300000

def small701 (r : ℝ) (M : Matrix D D L) : Prop := ∀ i j, v (M i j) ≤ r

def tri701 (r : ℝ) (l : D → ℝ) (M : Matrix D D L) : Prop :=
  small701 v r (M-1) ∧ ∀ i j, (M-1) i j ≠ 0 → l i < l j

include hr in
theorem one701 : tri701 v r l 1 := by
  simp [tri701,small701,hr]

theorem diag701 {M : Matrix D D L} (h : tri701 v r l M) (i : D) : M i i = 1 := by
  have hz : (M-1) i i = 0 := by
    by_contra h'
    exact lt_irrefl _ (h.2 i i h')
  simpa only [Matrix.sub_apply,Matrix.one_apply_eq,sub_eq_zero] using hz

theorem entry701 {M : Matrix D D L} (h : tri701 v r l M) {i j : D} (hij : i ≠ j) :
    v (M i j) ≤ r ∧ (M i j ≠ 0 → l i < l j) := by
  simpa only [Matrix.sub_apply,Matrix.one_apply_ne hij,sub_zero] using
    And.intro (h.1 i j) (h.2 i j)

variable [Fintype D] (hv : IsNonarchimedean v)

omit [DecidableEq D] in
theorem smallMul701 {M N : Matrix D D L} (h : small701 v r M)
    (k : small701 v r N) (hu : IsNonarchimedean v) (h₀ : 0 ≤ r) (h₁ : r ≤ 1) :
    small701 v r (M*N) := by
  intro i j
  rw [Matrix.mul_apply]
  refine sum694 v hu _ _ h₀ fun t _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_right (v.nonneg _) ((k t j).trans h₁)).trans (h i t)

include hr hr' hv in
theorem nearMul701 {M N : Matrix D D L} (h : small701 v r (M-1))
    (k : small701 v r (N-1)) : small701 v r (M*N-1) := by
  have he : M*N-1 = (M-1) + (N-1) + (M-1)*(N-1) := by noncomm_ring
  rw [he]
  intro i j
  rw [Matrix.add_apply,Matrix.add_apply]
  exact (hv _ _).trans (max_le ((hv _ _).trans (max_le (h i j) (k i j)))
    (smallMul701 v h k hv hr hr' i j))

include hr hr' hv in
theorem triMul701 {M N : Matrix D D L} (h : tri701 v r l M)
    (k : tri701 v r l N) : tri701 v r l (M*N) := by
  refine ⟨nearMul701 v hr hr' hv h.1 k.1,?_⟩
  intro i j hij
  by_contra hn
  have he : M*N-1 = (M-1) + (N-1) + (M-1)*(N-1) := by noncomm_ring
  apply hij
  have hm : (M-1) i j = 0 := by
    by_contra a
    exact hn (h.2 i j a)
  have hk : (N-1) i j = 0 := by
    by_contra a
    exact hn (k.2 i j a)
  rw [he,Matrix.add_apply,Matrix.add_apply,hm,hk,add_zero,zero_add,Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro t _
  by_cases h₁ : (M-1) i t = 0
  · rw [h₁,zero_mul]
  have h₂ : (N-1) t j = 0 := by
    by_contra a
    exact hn ((h.2 i t h₁).trans (k.2 t j a))
  rw [h₂,mul_zero]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.small701
#print axioms Erdos366.Skeleton.Neutral.tri701
#print axioms Erdos366.Skeleton.Neutral.one701
#print axioms Erdos366.Skeleton.Neutral.diag701
#print axioms Erdos366.Skeleton.Neutral.entry701
#print axioms Erdos366.Skeleton.Neutral.smallMul701
#print axioms Erdos366.Skeleton.Neutral.nearMul701
#print axioms Erdos366.Skeleton.Neutral.triMul701
