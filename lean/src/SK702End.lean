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
    (M : Matrix D D L) (p : D)
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000

def col702 : Matrix D D L := fun i j =>
  if j = p ∧ i ≠ p then M i p / M p p else 0

def row702 : Matrix D D L := fun i j =>
  if i = p ∧ j ≠ p then M p j / M p p else 0

theorem left702 (X : Matrix D D L) (i j : D) :
    (col702 M p * X) i j = col702 M p i p * X p j := by
  rw [Matrix.mul_apply,Finset.sum_eq_single p]
  · intro k _ hk
    simp [col702,hk]
  · simp

theorem right702 (X : Matrix D D L) (i j : D) :
    (X * row702 M p) i j = X i p * row702 M p p j := by
  rw [Matrix.mul_apply,Finset.sum_eq_single p]
  · intro k _ hk
    simp [row702,hk]
  · simp

theorem sq702 : col702 M p * col702 M p = 0 ∧ row702 M p * row702 M p = 0 := by
  constructor
  · ext i j
    rw [left702]
    simp [col702]
  · ext i j
    rw [right702]
    simp [row702]

theorem rebuild702 (hd : M p p ≠ 0) :
    M = (1 + col702 M p) * reduce700 M p * (1 + row702 M p) := by
  rw [add_mul,one_mul,mul_add,mul_one]
  ext i j
  simp only [Matrix.add_apply,right702,left702]
  by_cases hi : i = p
  · subst i
    by_cases hj : j = p
    · subst j
      simp [col702,row702,reduce700]
    · simp [col702,row702,reduce700,hj,Ne.symm hj]
      rw [mul_div_cancel₀ _ hd]
  by_cases hj : j = p
  · subst j
    simp [col702,row702,reduce700,hi,hd]
  simp [col702,row702,reduce700,hi,hj,Ne.symm hj,hd]
  field_simp
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.col702
#print axioms Erdos366.Skeleton.Neutral.row702
#print axioms Erdos366.Skeleton.Neutral.left702
#print axioms Erdos366.Skeleton.Neutral.right702
#print axioms Erdos366.Skeleton.Neutral.sq702
#print axioms Erdos366.Skeleton.Neutral.rebuild702
