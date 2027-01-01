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
    (v : AbsoluteValue L ℝ) {b c g : ℝ} (hb : 0 < b)
    (l w : D → ℝ) (z : D → L)
    (hz : ∀ i, v (z i) = Real.exp (-(w i/b)))
    (ho : ∀ i k, l i < l k → w i + g ≤ w k)
set_option maxHeartbeats 5200000
set_option maxRecDepth 18000

def scale714 (M : Matrix D D L) : Matrix D D L :=
  fun i j => z i * M i j / z j

include hz in
theorem push714 (M : Matrix D D L) :
    scale714 z M * diagonal z = diagonal z * M := by
  ext i j
  have hn : z j ≠ 0 := by
    intro h
    have hm := hz j
    rw [h,map_zero] at hm
    exact (Real.exp_pos _).ne hm
  rw [mul_diagonal,diagonal_mul,scale714,div_mul_cancel₀ _ hn]

omit [Fintype D] in
include hb hz ho in
theorem head714 {M : Matrix D D L} (h : tri701 v (Real.exp (c/b)) (-l) M) :
    tri701 v (Real.exp (-((g-c)/b))) (-l) (scale714 z M) := by
  have hd (i : D) : (scale714 z M - 1) i i = 0 := by
    have hn : z i ≠ 0 := by
      intro h'
      have hm := hz i
      rw [h',map_zero] at hm
      exact (Real.exp_pos _).ne hm
    rw [Matrix.sub_apply,scale714,diag701 v (-l) h i,mul_one,div_self hn,
      Matrix.one_apply_eq,sub_self]
  have hm (i j : D) (hne : (scale714 z M - 1) i j ≠ 0) : i ≠ j ∧ M i j ≠ 0 := by
    have hij : i ≠ j := by intro he; subst j; exact hne (hd i)
    refine ⟨hij,fun he => hne ?_⟩
    rw [Matrix.sub_apply,scale714,he,mul_zero,zero_div,Matrix.one_apply_ne hij,sub_zero]
  refine ⟨?_,fun i j hne => (entry701 v (-l) h (hm i j hne).1).2 (hm i j hne).2⟩
  intro i j
  by_cases hh : (scale714 z M - 1) i j = 0
  · rw [hh,map_zero]
    exact (Real.exp_pos _).le
  obtain ⟨hij,hn⟩ := hm i j hh
  obtain ⟨ha,he⟩ := entry701 v (-l) h hij
  have ht := he hn
  rw [Pi.neg_apply,Pi.neg_apply,neg_lt_neg_iff] at ht
  rw [Matrix.sub_apply,Matrix.one_apply_ne hij,sub_zero,scale714,map_div₀,map_mul,hz,hz,
    div_le_iff₀ (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have ht' := div_le_div_of_nonneg_right (ho _ _ ht) hb.le
  rw [add_div] at ht'
  rw [sub_div]
  linarith

include hz in
theorem restore714 (M A B : Matrix D D L) (h : A * B = 1) (x : D → L) :
    (scale714 z M * scale714 z A) *ᵥ (diagonal z *ᵥ (B *ᵥ x)) =
      diagonal z *ᵥ (M *ᵥ x) := by
  simp only [mulVec_mulVec]
  rw [← mul_assoc, mul_assoc (scale714 z M),push714 v w z hz,
    ← mul_assoc,push714 v w z hz,mul_assoc,h,mul_one]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.scale714
#print axioms Erdos366.Skeleton.Neutral.push714
#print axioms Erdos366.Skeleton.Neutral.head714
#print axioms Erdos366.Skeleton.Neutral.restore714
