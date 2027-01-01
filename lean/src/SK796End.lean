import SK789End
import SK775End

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
set_option maxHeartbeats 2900000

attribute [local instance] Fintype.toLocallyFiniteOrder

theorem closed796 {D : Type} [LinearOrder D] [Fintype D] (d : D → ℝ) {i j : D} (h : i ≤ j) :
    span775 d i j = ∑ k, if i ≤ k ∧ k ≤ j then d k else 0 := by
  rw [span775,min_eq_left h,max_eq_right h,← sum_filter]
  congr 1
  ext k
  simp

variable {h : ℕ} (s : Spacing.Data (h+1)) (d : Fin h → ℝ) (i j : Fin h)

def denom796 := |x789 s j - x789 s i| + span775 d i j

theorem symmetry796 : denom796 s d i j = denom796 s d j i := by
  rw [denom796,denom796,abs_sub_comm]
  simp only [span775,min_comm i j,max_comm i j]

theorem interval796 (hij : i ≤ j) :
    denom796 s d i j = z789 s d j.castSucc - z789 s d i.castSucc + d j := by
  have hsum : span775 d i j + pad789 d i.castSucc = pad789 d j.castSucc + d j := by
    have hj : d j = ∑ k, if j = k then d k else 0 := by simp
    rw [closed796 d hij,pad789,pad789,hj,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    simp only [Fin.castSucc_lt_castSucc_iff]
    split_ifs <;> first | ring1 | omega
  rw [denom796,abs_of_nonneg (sub_nonneg.mpr ((compression789 s).1 hij))]
  simp only [x789,z789]
  linarith only [hsum]

theorem self796 : denom796 s d i i = d i := by
  rw [interval796 s d i i le_rfl,sub_self,zero_add]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.closed796
#print axioms Erdos366.Skeleton.Neutral.denom796
#print axioms Erdos366.Skeleton.Neutral.symmetry796
#print axioms Erdos366.Skeleton.Neutral.interval796
#print axioms Erdos366.Skeleton.Neutral.self796
