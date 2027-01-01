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



open WindowPrice
open scoped BigOperators
variable (p : Plan d G)

omit [IsGalois ℚ E] in
/-- Even on the enlarged band the old marker pays an exponentially
small scaled width. There is no upper constraint on the ratio hi/lo. -/
theorem width231 (l : L) (J : Band)
    (h : p.κ₀ * Real.exp G < share d l * J.lo) :
    p.κ₀ * (expanded d l J 1 one_pos G).width ≤ Real.exp 1 / Real.exp G := by
  let I := expanded d l J 1 one_pos G
  let δ := Real.exp (-(Real.log G)^2)
  have hd : δ ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  have hlo : I.lo = share d l * J.lo * Real.exp (-δ) := by
    simp only [I,expanded,δ,mul_one]
  have h' : 1 ≤ Real.exp 1 * Real.exp (-δ) := by
    rw [← Real.exp_add,Real.one_le_exp_iff]
    linarith only [hd]
  have ha : 0 < share d l * J.lo := lt_trans (mul_pos p.pos (Real.exp_pos _)) h
  calc
    _ ≤ p.κ₀ * (1/I.lo) := mul_le_mul_of_nonneg_left
      (sub_le_self _ (one_div_pos.mpr (I.pos.trans I.lt)).le) p.pos.le
    _ = p.κ₀ / I.lo := by ring
    _ ≤ _ := by
      apply (div_le_div_iff₀ I.pos (Real.exp_pos _)).mpr
      refine h.le.trans ?_
      rw [hlo,mul_left_comm]
      exact le_mul_of_one_le_right ha.le h'


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.width231
