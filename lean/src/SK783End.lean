import SK782End
import SK780End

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


open Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000
variable {D H : Type} [LinearOrder D] [LinearOrder H] [Fintype D] [Fintype H]
  (l u : D → ℝ) (z d x : H → ℝ) (hw : ∀ i, l i ≤ u i)
  (ho : ∀ i j, i < j → u i ≤ l j)
  (hd : ∀ k, 0 < d k) (hx : ∀ m n, |x n - x m| ≤ |z n - z m|)

def loss783 (i j : D) :=
  let t := extra781 z d (u i) (l j)
  t^2 * change778 (loss777 t) (l j-u i) (u i-l i) (u j-l j)

include hw ho hd hx

theorem cell783 (m n : H) :
    (∑ i ∈ left782 z u m n, ∑ j ∈ right782 z l m n,
      d m * d n * change778 (loss777 (span775 d m n)) (l j-u i) (u i-l i) (u j-l j)) ≤
      d m*d n/(|x n-x m| + span775 d m n) := by
  have ht := positive781 d hd m n
  have hg : max (z m) (z n) - min (z m) (z n) = |z n - z m| := by
    rw [abs_sub_comm]
    rcases le_total (z m) (z n) with h|h
    · rw [max_eq_right h,min_eq_left h,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [max_eq_left h,min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
  have he := rectangle780 l u hw ho ht (left782 z u m n) (right782 z l m n)
    (min (z m) (z n)) (max (z m) (z n)) ((min_le_left _ _).trans (le_max_left _ _))
    (fun _ hi => (mem_filter.mp hi).2) (fun _ hj => (mem_filter.mp hj).2)
  rw [hg] at he
  simp only [← mul_sum]
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (he.trans (one_div_le_one_div_of_le
    (by positivity) (add_le_add (hx m n) le_rfl))) (mul_nonneg (hd m).le (hd n).le)

theorem lossBound783 (hz : Monotone z) :
    ∑ i, ∑ j, loss783 l u z d i j ≤
    ∑ m, ∑ n, d m * d n / (|x n - x m| + span775 d m n) := by
  have he := reorder782 z l u (fun i j m n =>
    d m * d n * change778 (loss777 (span775 d m n)) (l j-u i) (u i-l i) (u j-l j))
  refine le_trans ?_ (he.le.trans (sum_le_sum fun m _ => sum_le_sum fun n _ =>
    cell783 l u z d x hw ho hd hx m n))
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => split781 z d hz hd _ _
    (sub_nonneg.mpr (hw i)) (sub_nonneg.mpr (hw j)) (u i) (l j)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.loss783
#print axioms Erdos366.Skeleton.Neutral.cell783
#print axioms Erdos366.Skeleton.Neutral.lossBound783
