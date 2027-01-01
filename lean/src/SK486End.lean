import SK483End
import SK485End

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

theorem boundary486 (i : Fin 2) :
    (‖((frame485 P y).1 i (Fin.last N) : ℂ)‖⁻¹)^2 = fund484 P i (Fin.last N) := by
  rw [last485,Complex.norm_real,Real.norm_eq_abs,inv_pow,sq_abs,one_div,inv_pow,inv_inv,
    Real.sq_sqrt (pos484 _ _ _).le]

variable (hy : ∀ j, 0 < y j)
include hy

theorem factor486 (i : Fin 2) (j : Fin N) :
    factor480 (frame485 P y) i j =
      (amp482 (spent484 P i j*col485 P y i j) (high485 P y j) (y j) : ℂ) := by
  rw [factor480,live485,(valid485 P y hy j).2.1,amp482,Complex.ofReal_inv,Complex.ofReal_mul]

theorem slot486 (x : ℂ) (j : Fin N) :
    entry464 x (conj x) (factor480 (frame485 P y) 0 j)
      (factor480 (frame485 P y) 1 j) (mix480 ((frame485 P y).2 j) : ℂ) =
    slot483 (spent484 P 0 j) (spent484 P 1 j) (gap485 P y j) (y j) x := by
  rw [factor486 P y hy,factor486 P y hy,(valid485 P y hy j).2.2]
  simp only [slot483,col485,high485,ite_true,one_ne_zero,ite_false]

theorem row486 (φ : K →+* ℂ) (a : J → X)
    (hp : ∀ j, P.page 0 j = P.page 1 j)
    (hc : ∀ x, φ ((P.win 1).x x : K) = conj (φ ((P.win 0).x x : K))) :
    row480 P (frame485 P y) φ a =
      (fund484 P 0 (Fin.last N)+fund484 P 1 (Fin.last N))/2 +
      ∑ j, slot483 (spent484 P 0 j) (spent484 P 1 j) (gap485 P y j) (y j)
        (φ ((P.win 0).x (a (P.page 0 j)) : K)) := by
  rw [row480,boundary486,boundary486]
  congr 1
  exact sum_congr rfl fun j _ => by rw [← hp j,hc,slot486 P y hy]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.boundary486
#print axioms Erdos366.Skeleton.Neutral.factor486
#print axioms Erdos366.Skeleton.Neutral.slot486
#print axioms Erdos366.Skeleton.Neutral.row486
