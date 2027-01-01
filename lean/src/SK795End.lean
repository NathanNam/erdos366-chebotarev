import SK794End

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
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000
variable {h : ℕ} (s : Spacing.Data (h+1)) (d : Fin h → ℝ)
    (z : Fin (h+1) → ℝ) (i : Fin (h+1))

def first795 (j : Fin (h+1)) :=
  if j ≤ i then z i - (z j - s.m j) else (z j - s.m j - z i)⁻¹

def second795 (j : Fin (h+1)) :=
  if j < i then (z i - z j)⁻¹ else if i < j then z j - z i else 1

theorem regroup795 :
    pivot794 s z i = ∏ j, first795 s z i j * second795 z i j := by
  have hh : s.m i = ∏ j, if i = j then s.m j else 1 := by simp
  rw [pivot794,prod_filter,prod_filter,hh,← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rcases lt_trichotomy j i with e|e|e
  · simp only [first795,second795,ite_eq_left e,ite_eq_right e.ne',ite_eq_left e.le,
      ite_eq_right e.not_gt,one_mul,mul_one,div_eq_mul_inv]
  · subst j
    simp [first795,second795]
  · simp only [first795,second795,ite_eq_right e.not_ge,ite_eq_right e.not_gt,
      ite_eq_left e,ite_eq_right e.ne,one_mul,div_eq_mul_inv,mul_comm]

def component795 (j : Fin h) :=
  first795 s (z789 s d) i j.succ * second795 (z789 s d) i j.castSucc

theorem telescope795 :
    pivot794 s (z789 s d) i =
      z789 s d i * second795 (z789 s d) i (Fin.last h) * ∏ j, component795 s d i j := by
  rw [regroup795,prod_mul_distrib,Fin.prod_univ_succ (first795 s (z789 s d) i),
    Fin.prod_univ_castSucc (second795 (z789 s d) i)]
  have he : first795 s (z789 s d) i 0 = z789 s d i := by
    rw [first795,ite_eq_left (Fin.zero_le i),(ends789 s d).1,sub_self,sub_zero]
  simp only [he,component795,prod_mul_distrib]
  ring

theorem before795 (j : Fin h) (hj : j.castSucc < i) :
    component795 s d i j =
      (z789 s d i - (z789 s d j.castSucc + d j)) / (z789 s d i - z789 s d j.castSucc) := by
  have h₁ : j.succ ≤ i := Fin.le_def.mpr (Fin.lt_def.mp hj)
  rw [component795,first795,second795,ite_eq_left h₁,ite_eq_left hj,step789,div_eq_mul_inv]

theorem after795 (j : Fin h) (hj : i ≤ j.castSucc) :
    component795 s d i j =
      (if i < j.castSucc then z789 s d j.castSucc - z789 s d i else 1) /
        (z789 s d j.castSucc + d j - z789 s d i) := by
  have h₁ : ¬ j.succ ≤ i := not_le_of_gt (Fin.le_castSucc_iff.mp hj)
  rw [component795,first795,second795,ite_eq_right h₁,ite_eq_right (not_lt_of_ge hj),step789,div_eq_mul_inv,mul_comm]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.first795
#print axioms Erdos366.Skeleton.Neutral.second795
#print axioms Erdos366.Skeleton.Neutral.regroup795
#print axioms Erdos366.Skeleton.Neutral.component795
#print axioms Erdos366.Skeleton.Neutral.telescope795
#print axioms Erdos366.Skeleton.Neutral.before795
#print axioms Erdos366.Skeleton.Neutral.after795
