import SK481End
import SK484End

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
variable {K X J : Type} [Field K] {E₀ : Env X} {N : ℕ}
  (P : Mux K E₀ J (Fin 2) N) (y : Fin N → ℝ)

def gap485 (j : Fin N) := fund484 P 0 j.succ + fund484 P 1 j.succ +
  (spent484 P 0 j + spent484 P 1 j)/(2*y j)
def high485 (j : Fin N) :=
  height481 (spent484 P 0 j) (spent484 P 1 j) (gap485 P y j)
def col485 (i : Fin 2) (j : Fin N) :=
  (if i = 0 then upper481 else lower481) (spent484 P 0 j) (spent484 P 1 j) (gap485 P y j)
def frame485 : Charts480 N :=
  (fun i => Fin.lastCases (motive:=fun _ => ℝ) (1/Real.sqrt (fund484 P i (Fin.last N)))
    (fun j => y j / Real.sqrt (spent484 P i j * col485 P y i j)),
   fun j => parameter481 (spent484 P 0 j) (spent484 P 1 j) (gap485 P y j))

theorem live485 (i) (j : Fin N) :
    (frame485 P y).1 i j.castSucc = y j / Real.sqrt (spent484 P i j * col485 P y i j) := by
  simp [frame485]
theorem last485 (i) :
    (frame485 P y).1 i (Fin.last N) = 1/Real.sqrt (fund484 P i (Fin.last N)) := by
  simp [frame485]

variable (hy : ∀ j, 0 < y j)
include hy

theorem positive485 (j) : 0 < gap485 P y j :=
  add_pos (add_pos (pos484 P 0 _) (pos484 P 1 _))
    (div_pos (add_pos (paid484 P 0 _) (paid484 P 1 _)) (mul_pos (by norm_num) (hy _)))

theorem valid485 (j) :
    |(frame485 P y).2 j| < 1 ∧
    high480 ((frame485 P y).2 j) = Real.sqrt (high485 P y j) ∧
    mix480 ((frame485 P y).2 j) =
      Real.sqrt (coupling481 (spent484 P 0 j) (spent484 P 1 j) (gap485 P y j)) :=
  realize481 (paid484 P 0 j) (paid484 P 1 j) (positive485 P y hy j)

theorem nonzero485 (j) : 0 < high485 P y j := by
  have h := positive485 P y hy j
  have h₀ := paid484 P 0 j
  have h₁ := paid484 P 1 j
  unfold high485 height481
  positivity

theorem scale485 (i j) : 0 < col485 P y i j := by
  have h := positive485 P y hy j
  have h₀ := paid484 P 0 j
  have h₁ := paid484 P 1 j
  unfold col485
  split <;> simp only [upper481,lower481] <;> positivity

theorem good485 (i j) : 0 < (frame485 P y).1 i j := by
  induction j using Fin.lastCases with
  | last => rw [last485]; exact one_div_pos.mpr (Real.sqrt_pos.mpr (pos484 _ _ _))
  | cast j =>
    rw [live485]
    exact div_pos (hy _) (Real.sqrt_pos.mpr (mul_pos (paid484 _ _ _) (scale485 P y hy i j)))

theorem settle485 (i) (α : ℝ) :
    P.weight i/2 + debit484 P (col485 P y i) (high485 P y) i -
      charge439 P (center469 P α) (frame485 P y).1
        (fun j => high480 ((frame485 P y).2 j)) i + P.weight i*lossRate α =
    sideTotal387 (fund484 P i) y α :=
  column484 P i α _ _ _ _ y (scale485 P y hy i) (nonzero485 P y hy) hy
    (live485 P y i) (last485 P y i) (fun j => (valid485 P y hy j).2.1)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.gap485
#print axioms Erdos366.Skeleton.Neutral.high485
#print axioms Erdos366.Skeleton.Neutral.col485
#print axioms Erdos366.Skeleton.Neutral.frame485
#print axioms Erdos366.Skeleton.Neutral.live485
#print axioms Erdos366.Skeleton.Neutral.last485
#print axioms Erdos366.Skeleton.Neutral.positive485
#print axioms Erdos366.Skeleton.Neutral.valid485
#print axioms Erdos366.Skeleton.Neutral.nonzero485
#print axioms Erdos366.Skeleton.Neutral.scale485
#print axioms Erdos366.Skeleton.Neutral.good485
#print axioms Erdos366.Skeleton.Neutral.settle485
