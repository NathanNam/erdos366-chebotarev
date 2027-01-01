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


open WindowPrice Finset PowerPrice
variable {K X J : Type} [Field K] {E₀ : Env X} {N : ℕ}
  (P : Mux K E₀ J (Fin 2) N) (y : Fin N → ℝ)

def gap602 (j : Fin N) := fund484 P 0 j.succ + fund484 P 1 j.succ
def high602 (j : Fin N) :=
  height481 (spent484 P 0 j) (spent484 P 1 j) (gap602 P j)
def col602 (i : Fin 2) (j : Fin N) :=
  (if i = 0 then upper481 else lower481) (spent484 P 0 j) (spent484 P 1 j) (gap602 P j)
def frame602 : Charts480 N :=
  (fun i => Fin.lastCases (motive:=fun _ => ℝ) (1/Real.sqrt (fund484 P i (Fin.last N)))
    (fun j => y j / Real.sqrt (spent484 P i j * col602 P i j)),
   fun j => parameter481 (spent484 P 0 j) (spent484 P 1 j) (gap602 P j))

theorem live602 (i) (j : Fin N) :
    (frame602 P y).1 i j.castSucc = y j / Real.sqrt (spent484 P i j * col602 P i j) := by
  simp [frame602]
theorem last602 (i) :
    (frame602 P y).1 i (Fin.last N) = 1/Real.sqrt (fund484 P i (Fin.last N)) := by
  simp [frame602]

variable (hy : ∀ j, 0 < y j)
theorem positive602 (j) : 0 < gap602 P j :=
  add_pos (pos484 P 0 _) (pos484 P 1 _)

theorem valid602 (j) :
    |(frame602 P y).2 j| < 1 ∧
    high480 ((frame602 P y).2 j) = Real.sqrt (high602 P j) ∧
    mix480 ((frame602 P y).2 j) =
      Real.sqrt (coupling481 (spent484 P 0 j) (spent484 P 1 j) (gap602 P j)) :=
  realize481 (paid484 P 0 j) (paid484 P 1 j) (positive602 P j)

theorem nonzero602 (j) : 0 < high602 P j := by
  have h := positive602 P j
  have h₀ := paid484 P 0 j
  have h₁ := paid484 P 1 j
  unfold high602 height481
  positivity

theorem scale602 (i j) : 0 < col602 P i j := by
  have h := positive602 P j
  have h₀ := paid484 P 0 j
  have h₁ := paid484 P 1 j
  unfold col602
  split <;> simp only [upper481,lower481] <;> positivity

theorem same602 : (frame602 P y).2 = (frame485 P (fun _ => 0)).2 := by
  funext j
  simp [frame602,frame485,gap485,gap602]

include hy

theorem good602 (i j) : 0 < (frame602 P y).1 i j := by
  induction j using Fin.lastCases with
  | last => rw [last602]; exact one_div_pos.mpr (Real.sqrt_pos.mpr (pos484 _ _ _))
  | cast j =>
    rw [live602]
    exact div_pos (hy _) (Real.sqrt_pos.mpr (mul_pos (paid484 _ _ _) (scale602 P i j)))

theorem settle602 (i) (α : ℝ) :
    P.weight i/2 + debit484 P (col602 P i) (high602 P) i -
      charge439 P (center469 P α) (frame602 P y).1
        (fun j => high480 ((frame602 P y).2 j)) i + P.weight i*lossRate α =
    sideTotal387 (fund484 P i) y α :=
  column484 P i α _ _ _ _ y (scale602 P i) (nonzero602 P) hy
    (live602 P y i) (last602 P y i) (fun j => (valid602 P y j).2.1)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.gap602
#print axioms Erdos366.Skeleton.Neutral.high602
#print axioms Erdos366.Skeleton.Neutral.col602
#print axioms Erdos366.Skeleton.Neutral.frame602
#print axioms Erdos366.Skeleton.Neutral.live602
#print axioms Erdos366.Skeleton.Neutral.last602
#print axioms Erdos366.Skeleton.Neutral.positive602
#print axioms Erdos366.Skeleton.Neutral.valid602
#print axioms Erdos366.Skeleton.Neutral.nonzero602
#print axioms Erdos366.Skeleton.Neutral.scale602
#print axioms Erdos366.Skeleton.Neutral.same602
#print axioms Erdos366.Skeleton.Neutral.good602
#print axioms Erdos366.Skeleton.Neutral.settle602
