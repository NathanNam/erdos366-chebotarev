import SK602End
import SK486End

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


open scoped ComplexConjugate
open WindowPrice Finset
variable {K X J : Type} [Field K] {E₀ : Env X} {N : ℕ}
  (P : Mux K E₀ J (Fin 2) N) (y : Fin N → ℝ)
set_option maxHeartbeats 1200000

theorem boundary603 (i : Fin 2) :
    (‖((frame602 P y).1 i (Fin.last N) : ℂ)‖⁻¹)^2 = fund484 P i (Fin.last N) := by
  rw [last602,Complex.norm_real,Real.norm_eq_abs,inv_pow,sq_abs,one_div,inv_pow,inv_inv,
    Real.sq_sqrt (pos484 _ _ _).le]



theorem factor603 (i : Fin 2) (j : Fin N) :
    factor480 (frame602 P y) i j =
      (amp482 (spent484 P i j*col602 P i j) (high602 P j) (y j) : ℂ) := by
  rw [factor480,live602,(valid602 P y j).2.1,amp482,Complex.ofReal_inv,Complex.ofReal_mul]

theorem slot603 (x : ℂ) (j : Fin N) :
    entry464 x (conj x) (factor480 (frame602 P y) 0 j)
      (factor480 (frame602 P y) 1 j) (mix480 ((frame602 P y).2 j) : ℂ) =
    slot483 (spent484 P 0 j) (spent484 P 1 j) (gap602 P j) (y j) x := by
  rw [factor603 P y,factor603 P y,(valid602 P y j).2.2]
  simp only [slot483,col602,high602,ite_true,one_ne_zero,ite_false]

theorem row603 (φ : K →+* ℂ) (a : J → X)
    (hp : ∀ j, P.page 0 j = P.page 1 j)
    (hc : ∀ x, φ ((P.win 1).x x : K) = conj (φ ((P.win 0).x x : K))) :
    row480 P (frame602 P y) φ a =
      (fund484 P 0 (Fin.last N)+fund484 P 1 (Fin.last N))/2 +
      ∑ j, slot483 (spent484 P 0 j) (spent484 P 1 j) (gap602 P j) (y j)
        (φ ((P.win 0).x (a (P.page 0 j)) : K)) := by
  rw [row480,boundary603,boundary603]
  congr 1
  exact sum_congr rfl fun j _ => by rw [← hp j,hc,slot603 P y]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.boundary603
#print axioms Erdos366.Skeleton.Neutral.factor603
#print axioms Erdos366.Skeleton.Neutral.slot603
#print axioms Erdos366.Skeleton.Neutral.row603
