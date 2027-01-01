import SK486End
import SK487End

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


open scoped BigOperators ComplexConjugate
open WindowPrice Finset PowerPrice
variable {K X J : Type} [Field K] [NumberField K] {E₀ : Env X} {N : ℕ}
  [Fintype X] [Fintype J] [Nonempty X] (P : Mux K E₀ J (Fin 2) N) (y : Fin N → ℝ)

def terms488 (j : Fin N) :=
  mean487 P (fund484 P 0 j.succ) (fund484 P 1 j.succ)
    (spent484 P 0 j) (spent484 P 1 j) (y j)

theorem total488 (hy : ∀ j, 0 < y j)
    (hp : ∀ j, P.page 0 j = P.page 1 j)
    (hc : ∀ (φ : K →+* ℂ) x, φ ((P.win 1).x x : K) = conj (φ ((P.win 0).x x : K))) :
    (𝔼 φ, 𝔼 a, row480 P (frame485 P y) φ a) =
    (fund484 P 0 (Fin.last N)+fund484 P 1 (Fin.last N))/2 + ∑ j, terms488 P y j := by
  have h (φ : K →+* ℂ) (a : J → X) := row486 P y hy φ a hp (hc φ)
  simp only [h,expect_add_distrib,Fintype.expect_const,expect_sum_comm]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  refine expect_congr rfl fun φ _ => ?_
  exact point487 (P.page 0 j) (fun x =>
    slot483 (spent484 P 0 j) (spent484 P 1 j) (gap485 P y j) (y j) (sample487 P φ x))

def fees488 :=
  ∑ j : Fin N, extra387 (fund484 P 0 j.castSucc) (fund484 P 1 j.castSucc)
    (fund484 P 0 j.succ) (fund484 P 1 j.succ) (y j)

omit [Fintype J] in
theorem bound488 (hy : ∀ j, 1 ≤ y j) (hcap : ∀ j, moment487 P ≤ y j ^ 2) :
    (fund484 P 0 (Fin.last N)+fund484 P 1 (Fin.last N))/2 + (∑ j, terms488 P y j) ≤
    P.weight 0/2 + debit484 P (col485 P y 0) (high485 P y) 0 +
    (P.weight 1/2 + debit484 P (col485 P y 1) (high485 P y) 1) + fees488 P y := by
  let g (i : Fin 2) (j : Fin N) :=
    (spent484 P i j * Real.log (col485 P y i j) + fund484 P i j.succ * Real.log (high485 P y j))/2
  have h (j : Fin N) :
      terms488 P y j ≤ spent484 P 0 j / 2 + spent484 P 1 j / 2 + g 0 j + g 1 j +
        extra387 (fund484 P 0 j.castSucc) (fund484 P 1 j.castSucc)
          (fund484 P 0 j.succ) (fund484 P 1 j.succ) (y j) := by
    refine le_trans (pooled487 P (pos484 P 0 j.succ) (pos484 P 1 j.succ)
      (paid484 P 0 j) (paid484 P 1 j) (hy j) (hcap j)) ?_
    have ha (i) : fund484 P i j.succ + spent484 P i j = fund484 P i j.castSucc := by
      rw [split484]; ring
    rw [ha,ha]
    simp only [log487,g,gap485,high485,col485,ite_true,one_ne_zero,ite_false]
    exact le_of_eq (by ring)
  have hsum := Finset.sum_le_sum (s:=univ) (fun j _ => h j)
  simp only [sum_add_distrib,← sum_div] at hsum
  change _ ≤ P.weight 0/2 + (∑ j, g 0 j) + (P.weight 1/2 + ∑ j, g 1 j) + fees488 P y
  unfold fees488
  linarith only [sum484 P 0,sum484 P 1,hsum]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.terms488
#print axioms Erdos366.Skeleton.Neutral.total488
#print axioms Erdos366.Skeleton.Neutral.fees488
#print axioms Erdos366.Skeleton.Neutral.bound488
