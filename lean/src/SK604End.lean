import SK601End
import SK603End
import SK507End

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


open WindowPrice Finset PowerPrice
open scoped ComplexConjugate BigOperators
variable {K X J : Type} [Field K] {E₀ : Env X} {N : ℕ}
  (P : Mux K E₀ J (Fin 2) N) (y : Fin N → ℝ)
set_option maxHeartbeats 3600000


def adj604 (i : Fin 2) (j : Fin N) :=
  (spent484 P i j * Real.log (col602 P i j) +
    fund484 P i j.succ * Real.log (high602 P j))/2

variable (hy : ∀ j, 1 ≤ y j)
  (hr : ∀ j, 4*spent484 P 0 j*spent484 P 1 j ≤
    3*(spent484 P 0 j+spent484 P 1 j)*gap602 P j*y j)
include hy hr

theorem slot604 (j : Fin N) (x z : ℂ) (hc : z = conj x) :
    entry464 x z (factor480 (frame602 P y) 0 j) (factor480 (frame602 P y) 1 j)
      (mix480 ((frame602 P y).2 j) : ℂ) ≤
    part506 P y 0 j x + part506 P y 1 j z + adj604 P 0 j + adj604 P 1 j +
      fee506 P y True j := by
  have ha (i) : fund484 P i j.succ + spent484 P i j = fund484 P i j.castSucc := by
    rw [split484]; ring
  rw [hc,slot603 P y]
  have he := price601 (pos484 P 0 j.succ) (pos484 P 1 j.succ)
    (paid484 P 0 j) (paid484 P 1 j) (hy j) (hr j) x
  dsimp only at he
  rw [ha,ha] at he
  refine he.le.trans_eq ?_
  simp only [part506,fee506,adj604,Complex.norm_conj,col602,high602,gap602,
    ite_true,one_ne_zero,ite_false]
  ring

theorem row604 (α : ℝ) (φ : K →+* ℂ) (a : J → X) (hp : ∀ j, P.page 0 j = P.page 1 j)
    (hc : ∀ x, φ ((P.win 1).x x : K) = conj (φ ((P.win 0).x x : K))) :
    row480 P (frame602 P y) φ a -
      (∑ i, charge439 P (center469 P α) (frame602 P y).1
        (fun j => high480 ((frame602 P y).2 j)) i) +
      (∑ i, P.weight i * lossRate α) ≤
      chain507 P y True α + (∑ j, drift507 P y 0 j φ a) + ∑ j, drift507 P y 1 j φ a := by
  have h (j : Fin N) := slot604 P y hy hr j
    (φ ((P.win 0).x (a (P.page 0 j)) : K)) (φ ((P.win 1).x (a (P.page 1 j)) : K))
    (by rw [← hp j,hc])
  have hh := sum_le_sum (s:=univ) fun j _ => h j
  simp only [sum_add_distrib] at hh
  rw [row480,boundary603,boundary603,expand507 P y True hy,Fin.sum_univ_two,Fin.sum_univ_two]
  simp only [drift507,sum_sub_distrib,← sum_div]
  have hy' j := zero_lt_one.trans_le (hy j)
  have hs (i) := settle602 P y hy' i α
  simp only [adj604] at hh
  simp only [debit484] at hs
  linarith only [hh,hs 0,hs 1,sum484 P 0,sum484 P 1]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.adj604
#print axioms Erdos366.Skeleton.Neutral.slot604
#print axioms Erdos366.Skeleton.Neutral.row604
