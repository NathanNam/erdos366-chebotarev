import SK703End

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
variable {D L : Type} [Field L] [DecidableEq D] [Fintype D]
    (v : AbsoluteValue L ℝ) {r : ℝ} (l : D → ℝ)
    (q : D → L) (hq : ∀ i, q i ≠ 0)
set_option maxHeartbeats 4400000

def cross706 (U : Matrix D D L) : Matrix D D L :=
  fun i j => U i j * q j / q i

include hq in
theorem slide706 (U : Matrix D D L) :
    U * diagonal q = diagonal q * cross706 q U := by
  ext i j
  rw [mul_diagonal,diagonal_mul,cross706,mul_div_cancel₀ _ (hq i)]

omit [Fintype D] in
include hq in
theorem one706 : cross706 q 1 = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    rw [cross706,Matrix.one_apply_eq,one_mul,div_self (hq i)]
  rw [cross706,Matrix.one_apply_ne h,zero_mul,zero_div]

omit [DecidableEq D] in
include hq in
theorem mul706 (U V : Matrix D D L) : cross706 q (U*V) = cross706 q U * cross706 q V := by
  ext i j
  rw [cross706,Matrix.mul_apply,Finset.sum_mul,Finset.sum_div,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  change U i k * V k j * q j / q i = U i k * q k / q i * (V k j * q j / q k)
  have h := hq k
  have hi := hq i
  field_simp

variable (hw : ∀ i j, l i < l j → v (q j) ≤ v (q i))

omit [Fintype D] in
include hq hw in
theorem tri706 {U : Matrix D D L} (h : tri701 v r l U) :
    tri701 v r l (cross706 q U) := by
  have he : cross706 q U - 1 = cross706 q (U-1) := by
    ext i j
    rw [Matrix.sub_apply,cross706,cross706,Matrix.sub_apply,sub_mul,sub_div]
    have ht := congrArg (fun M : Matrix D D L => M i j) (one706 q hq)
    exact congrArg (fun a => U i j * q j / q i - a) ht.symm
  have ht (i j : D) (hu : cross706 q (U-1) i j ≠ 0) : l i < l j := by
    apply h.2
    intro hh
    exact hu (by rw [cross706,hh,zero_mul,zero_div])
  rw [tri701,he]
  refine ⟨?_,ht⟩
  intro i j
  by_cases hh : (U-1) i j = 0
  · simpa only [cross706,hh,zero_mul,zero_div] using h.1 i j
  rw [cross706,map_div₀,map_mul,div_le_iff₀ (v.pos (hq i))]
  exact mul_le_mul (h.1 i j) (hw _ _ (h.2 _ _ hh)) (v.nonneg _)
    ((v.nonneg _).trans (h.1 i j))

include hq hw in
theorem pair706 {U V : Matrix D D L} (h : pair703 v r l U V) :
    pair703 v r l (cross706 q U) (cross706 q V) := by
  refine ⟨tri706 v l q hq hw h.pos,tri706 v l q hq hw h.neg,?_,?_⟩
  · rw [← mul706 q hq,h.mul,one706 q hq]
  · rw [← mul706 q hq,h.rev,one706 q hq]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cross706
#print axioms Erdos366.Skeleton.Neutral.slide706
#print axioms Erdos366.Skeleton.Neutral.one706
#print axioms Erdos366.Skeleton.Neutral.mul706
#print axioms Erdos366.Skeleton.Neutral.tri706
#print axioms Erdos366.Skeleton.Neutral.pair706
