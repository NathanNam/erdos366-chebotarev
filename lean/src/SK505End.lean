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


open WindowPrice Finset PowerPrice
variable {K X J : Type} [Field K] {E₀ : Env X} {N : ℕ}
  (P : Mux K E₀ J (Fin 2) N) (y : Fin N → ℝ)
set_option maxHeartbeats 980000

def flat505 : Charts480 N :=
  (fun i => Fin.lastCases (motive:=fun _ => ℝ) (1/Real.sqrt (fund484 P i (Fin.last N)))
    (fun j => y j / Real.sqrt (spent484 P i j)), fun _ => 0)

theorem last505 (i) :
    (flat505 P y).1 i (Fin.last N) = 1/Real.sqrt (fund484 P i (Fin.last N)) := by
  simp [flat505]

theorem live505 (i) (j : Fin N) :
    (flat505 P y).1 i j.castSucc = y j / Real.sqrt (spent484 P i j) := by
  simp [flat505]

theorem boundary505 (i) :
    (‖((flat505 P y).1 i (Fin.last N) : ℂ)‖⁻¹)^2 = fund484 P i (Fin.last N) := by
  rw [last505,Complex.norm_real,Real.norm_eq_abs,inv_pow,sq_abs,one_div,inv_pow,inv_inv,
    Real.sq_sqrt (pos484 _ _ _).le]

theorem factor505 (i) (j : Fin N) :
    ‖factor480 (flat505 P y) i j‖^2 = spent484 P i j / (y j)^2 := by
  have h : high480 ((flat505 P y).2 j) = 1 := by simp [flat505,high480]
  rw [factor480,live505,h,Complex.ofReal_one,mul_one,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,inv_pow,sq_abs,div_pow,Real.sq_sqrt (paid484 P i j).le,inv_div]

theorem slot505 (x z : ℂ) (j : Fin N) :
    entry464 x z (factor480 (flat505 P y) 0 j) (factor480 (flat505 P y) 1 j)
      (mix480 ((flat505 P y).2 j) : ℂ) =
    spent484 P 0 j / 2 * ((‖x‖^2 + 1)/(y j)^2) +
    spent484 P 1 j / 2 * ((‖z‖^2 + 1)/(y j)^2) := by
  have h : mix480 ((flat505 P y).2 j) = 0 := by simp [flat505,mix480]
  rw [entry464,factor505,factor505,h,Complex.ofReal_zero]
  simp only [zero_mul,Complex.zero_re]
  ring

variable (hy : ∀ j, 0 < y j)
include hy

theorem good505 (i j) : 0 < (flat505 P y).1 i j := by
  induction j using Fin.lastCases with
  | last => rw [last505]; exact one_div_pos.mpr (Real.sqrt_pos.mpr (pos484 _ _ _))
  | cast j => rw [live505]; exact div_pos (hy _) (Real.sqrt_pos.mpr (paid484 _ _ _))

theorem settle505 (i) (α : ℝ) :
    P.weight i/2 - charge439 P (center469 P α) (flat505 P y).1
        (fun j => high480 ((flat505 P y).2 j)) i + P.weight i*lossRate α =
    sideTotal387 (fund484 P i) y α := by
  have he := column484 P i α (flat505 P y).1 (fun j => high480 ((flat505 P y).2 j))
    (fun _ => 1) (fun _ => 1) y (fun _ => one_pos) (fun _ => one_pos) hy
    (fun j => by rw [live505,mul_one]) (last505 P y i) (fun j => by simp [flat505,high480])
  simpa only [debit484,Real.log_one,mul_zero,add_zero,zero_div,sum_const_zero] using he

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.flat505
#print axioms Erdos366.Skeleton.Neutral.last505
#print axioms Erdos366.Skeleton.Neutral.live505
#print axioms Erdos366.Skeleton.Neutral.boundary505
#print axioms Erdos366.Skeleton.Neutral.factor505
#print axioms Erdos366.Skeleton.Neutral.slot505
#print axioms Erdos366.Skeleton.Neutral.good505
#print axioms Erdos366.Skeleton.Neutral.settle505
