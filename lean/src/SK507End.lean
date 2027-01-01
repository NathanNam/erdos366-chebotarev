import SK506End
import SK286Raw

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

def drift507 (i : Fin 2) (j : Fin N) (φ : K →+* ℂ) (a : J → X) :=
  part506 P y i j (φ ((P.win i).x (a (P.page i j)) : K)) - spent484 P i j/2

def chain507 (α : ℝ) :=
  (∑ j : Fin N, target286 b (fund484 P 0 j.succ) (fund484 P 1 j.succ)
    (spent484 P 0 j) (spent484 P 1 j) (y j)) +
    terminal259 (fund484 P 0 (Fin.last N)) (fund484 P 1 (Fin.last N)) +
    (P.weight 0+P.weight 1)*Real.exp (-2*α)/2

variable (hy : ∀ j, 1 ≤ y j)
include hy

theorem expand507 (α : ℝ) :
    chain507 P y b α = sideTotal387 (fund484 P 0) y α +
      sideTotal387 (fund484 P 1) y α + ∑ j, fee506 P y b j := by
  have hh := joint387 (fund484 P 0) (fund484 P 1) y
    (fun j => zero_lt_one.trans_le (hy j)) α
  simp only [first484,← split484] at hh
  by_cases hb : b
  · simp only [chain507,fee506,target286,ite_eq_left hb,add_zero]
    exact hh.symm
  · have ha (i) (j : Fin N) : fund484 P i j.succ + spent484 P i j = fund484 P i j.castSucc := by
      rw [split484]; ring
    simp only [chain507,fee506,target286,ite_eq_right hb,ha,sum_add_distrib]
    linarith only [hh]

theorem row507 (α : ℝ) (φ : K →+* ℂ) (a : J → X) (hp : ∀ j, P.page 0 j = P.page 1 j)
    (hc : b → ∀ x, φ ((P.win 1).x x : K) = conj (φ ((P.win 0).x x : K))) :
    row480 P (pick506 P y b) φ a -
      (∑ i, charge439 P (center469 P α) (pick506 P y b).1
        (fun j => high480 ((pick506 P y b).2 j)) i) +
      (∑ i, P.weight i * lossRate α) ≤
      chain507 P y b α + (∑ j, drift507 P y 0 j φ a) + ∑ j, drift507 P y 1 j φ a := by
  have h (j : Fin N) := slot506 P y b hy j
    (φ ((P.win 0).x (a (P.page 0 j)) : K)) (φ ((P.win 1).x (a (P.page 1 j)) : K))
    (fun hb => by rw [← hp j,hc hb])
  have hh := sum_le_sum (s:=univ) fun j _ => h j
  simp only [sum_add_distrib] at hh
  rw [row480,edge506,edge506,expand507 P y b hy,Fin.sum_univ_two,Fin.sum_univ_two]
  simp only [drift507,sum_sub_distrib,← sum_div]
  linarith only [hh,settle506 P y b hy 0 α,settle506 P y b hy 1 α,sum484 P 0,sum484 P 1]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.drift507
#print axioms Erdos366.Skeleton.Neutral.chain507
#print axioms Erdos366.Skeleton.Neutral.expand507
#print axioms Erdos366.Skeleton.Neutral.row507
