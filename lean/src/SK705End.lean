import SK701End
import SK700End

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
variable {L D : Type} [Field L] [DecidableEq D] [Fintype D]
    (v : AbsoluteValue L ℝ) {b c g : ℝ} (hb : 0 < b) (hu : IsNonarchimedean v)
    (hc : 0 ≤ c) (hg : 2*c < g)
    (l w : D → ℝ) (hw : ∀ i k, l i < l k → w i ≤ w k)
set_option maxHeartbeats 6200000
set_option maxRecDepth 15000
local notation "r₀" => Real.exp (-((g-c)/b))

omit [Fintype D] [DecidableEq D] in
include hb hc in
theorem all705 {M : Matrix D D L} (hm : scores700 v b c w M) (i j : D) :
    v (M i j) ≤ Real.exp (-((max (w i) (w j)-c)/b)) := by
  by_cases he : i = j
  · subst j
    rw [hm.1,max_self,Real.exp_le_exp,neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (sub_le_self _ hc) hb.le
  exact hm.2 i j he

include hb hu hc hg hw in
theorem right705 {M A : Matrix D D L} (hm : scores700 v b c w M) (ha : tri701 v r₀ (-l) A) :
    scores700 v b c w (M*A) := by
  let E := A-1
  have herr (i j : D) : v ((M*E) i j) ≤ Real.exp (-((max (w i) (w j) + (g-2*c))/b)) := by
    rw [Matrix.mul_apply]
    refine sum694 v hu _ _ (Real.exp_pos _).le fun t _ => ?_
    by_cases ht : E t j = 0
    · rw [ht,mul_zero,map_zero]
      exact (Real.exp_pos _).le
    have h := ha.2 t j ht
    rw [Pi.neg_apply,Pi.neg_apply,neg_lt_neg_iff] at h
    rw [map_mul]
    refine (mul_le_mul (all705 v hb hc w hm i t) (ha.1 t j)
      (v.nonneg _) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp,← neg_add,neg_le_neg_iff,← add_div]
    apply div_le_div_of_nonneg_right _ hb.le
    linarith only [max_le_max_left (w i) (hw j t h)]
  have he : M*A = M + M*E := by rw [show E = A-1 from rfl,mul_sub,mul_one,add_comm M,sub_add_cancel]
  rw [he]
  constructor
  · intro i
    have h := herr i i
    rw [max_self] at h
    have ht : v ((M*E) i i) < v (M i i) := by
      rw [hm.1]
      refine h.trans_lt ?_
      rw [Real.exp_lt_exp,neg_lt_neg_iff]
      exact (div_lt_div_iff_of_pos_right hb).mpr (by linarith)
    rw [Matrix.add_apply,hu.add_eq_left_of_lt v.map_neg ht,hm.1]
  · intro i j hij
    rw [Matrix.add_apply]
    refine (hu _ _).trans (max_le (hm.2 i j hij) ((herr i j).trans ?_))
    rw [Real.exp_le_exp,neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (by linarith) hb.le

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.all705
#print axioms Erdos366.Skeleton.Neutral.right705
