import SK505End
import SK488End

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
  (P : Mux K E₀ J (Fin 2) N) (y : Fin N → ℝ) (b : Prop)
set_option maxHeartbeats 1200000

def pick506 := if b then frame485 P y else flat505 P y
def adj506 (i : Fin 2) (j : Fin N) :=
  if b then (spent484 P i j * Real.log (col485 P y i j) +
    fund484 P i j.succ * Real.log (high485 P y j))/2 else 0

def fee506 (j : Fin N) :=
  let q := fund484 P 0 j.succ
  let t := fund484 P 1 j.succ
  let w := fund484 P 0 j.castSucc
  let v := fund484 P 1 j.castSucc
  extra387 w v q t (y j) + if b then 0 else rawBetween (q,w) (-v,-t)/2

def part506 (i : Fin 2) (j : Fin N) (x : ℂ) :=
  spent484 P i j/2 * ((‖x‖^2+1)/(y j)^2)

theorem edge506 (i) :
    (‖((pick506 P y b).1 i (Fin.last N) : ℂ)‖⁻¹)^2 = fund484 P i (Fin.last N) := by
  unfold pick506
  split
  · exact boundary486 P y i
  · exact boundary505 P y i

variable (hy : ∀ j, 1 ≤ y j)
include hy

theorem valid506 :
    (∀ i j, 0 < (pick506 P y b).1 i j) ∧ ∀ j, |(pick506 P y b).2 j| < 1 := by
  have h j := zero_lt_one.trans_le (hy j)
  unfold pick506
  split
  · exact ⟨good485 P y h,fun j => (valid485 P y h j).1⟩
  · exact ⟨good505 P y h,fun j => by simp [flat505]⟩

theorem settle506 (i) (α : ℝ) :
    P.weight i/2 + (∑ j, adj506 P y b i j) -
      charge439 P (center469 P α) (pick506 P y b).1
        (fun j => high480 ((pick506 P y b).2 j)) i + P.weight i*lossRate α =
    sideTotal387 (fund484 P i) y α := by
  have h j := zero_lt_one.trans_le (hy j)
  by_cases hb : b
  · simp only [adj506,pick506,ite_eq_left hb]
    exact settle485 P y h i α
  · simp only [adj506,pick506,ite_eq_right hb,sum_const_zero,add_zero]
    exact settle505 P y h i α

theorem slot506 (j : Fin N) (x z : ℂ) (hc : b → z = conj x) :
    entry464 x z (factor480 (pick506 P y b) 0 j) (factor480 (pick506 P y b) 1 j)
      (mix480 ((pick506 P y b).2 j) : ℂ) ≤
    part506 P y 0 j x + part506 P y 1 j z + adj506 P y b 0 j + adj506 P y b 1 j +
      fee506 P y b j := by
  have h j := zero_lt_one.trans_le (hy j)
  have ha (i) : fund484 P i j.succ + spent484 P i j = fund484 P i j.castSucc := by
    rw [split484]; ring
  by_cases hb : b
  · rw [hc hb,pick506,ite_eq_left hb,slot486 P y h]
    have he := price483 (pos484 P 0 j.succ) (pos484 P 1 j.succ)
      (paid484 P 0 j) (paid484 P 1 j) (hy j) x
    dsimp only at he
    rw [ha,ha] at he
    refine he.le.trans_eq ?_
    simp only [part506,fee506,adj506,ite_eq_left hb,Complex.norm_conj,gap485,
      col485,high485,ite_true,one_ne_zero,ite_false]
    ring
  · rw [pick506,ite_eq_right hb,slot505]
    have hj : 0 ≤ Real.log (1+jointConstant/y j) :=
      Real.log_nonneg (le_add_of_nonneg_right (div_nonneg
        (le_trans (by norm_num) constantLower241.le) (h j).le))
    have hx := mul_nonneg (half_pos (add_pos (paid484 P 0 j) (paid484 P 1 j))).le hj
    simp only [adj506,fee506,ite_eq_right hb,extra387,← split484]
    unfold part506
    linarith only [hx]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pick506
#print axioms Erdos366.Skeleton.Neutral.adj506
#print axioms Erdos366.Skeleton.Neutral.fee506
#print axioms Erdos366.Skeleton.Neutral.part506
#print axioms Erdos366.Skeleton.Neutral.edge506
#print axioms Erdos366.Skeleton.Neutral.valid506
#print axioms Erdos366.Skeleton.Neutral.settle506
#print axioms Erdos366.Skeleton.Neutral.slot506
