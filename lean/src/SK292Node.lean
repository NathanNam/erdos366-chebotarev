import Q58Node
import SK241Quad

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


open Matrix Erdos366.Change
open scoped Matrix.Norms.L2Operator
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ
set_option maxHeartbeats 7800000

def swap292 (c : ℂ) : M₂ := !![0,c;c,0]

def diag292 (t : ℂ) : M₂ := !![t,0;0,t]

theorem sym292 (x : ℂ) : (swap292 x).IsSymm := by
  unfold IsSymm
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem ne292 {c x : ℂ} (hc : ‖c‖ < 1) (hx : ‖x‖ < 1) : 1 + c*x ≠ 0 := by
  have h : ‖c*x‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hx.le).trans_lt hc
  intro h0
  rw [show c*x = -1 by linear_combination h0,norm_neg,norm_one] at h
  exact (lt_irrefl _ h)

theorem inv292 {t : ℂ} (ht : t ≠ 0) : (diag292 t)⁻¹ = diag292 (t⁻¹) := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diag292,Matrix.mul_apply,Fin.sum_univ_two,ht]

theorem denom292 (c x : ℂ) :
    denom (swap292 x) (swap292 c) = diag292 (1+c*x) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [denom,diag292,swap292,mul_comm]

theorem residual292 (t c : ℂ) (ht : star t * t = 1 - star c * c) :
    (diag292 t)ᴴ * diag292 t = 1 - (swap292 c)ᴴ * swap292 c := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diag292,swap292,Matrix.mul_apply,Fin.sum_univ_two] <;> exact ht

theorem shift292 (x u v h k : ℂ) :
    shift (swap292 x) ![u,v] ![h,k] =
      ![u+h+x*star k,v+k+x*star h] := by
  funext i
  fin_cases i <;> simp [shift,swap292,dotProduct,Fin.sum_univ_two]

theorem move292 (t c x u v : ℂ) (hd : 1+c*x ≠ 0) :
    moved (diag292 t) (swap292 x) (swap292 c) ![u,v] =
      ![t*u/(1+c*x),t*v/(1+c*x)] := by
  rw [moved,denom292,inv292 hd]
  funext i
  fin_cases i <;>
    simp [diag292,div_eq_mul_inv] <;> ring

theorem squeeze292 (t c x : ℂ) (ht : star t = t) (ht0 : t ≠ 0) (hd : 1+c*x ≠ 0) :
    squeeze (diag292 t) (swap292 x) (swap292 c) = swap292 ((x+star c)/(1+c*x)) := by
  have hr : (diag292 t).map star = diag292 t := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diag292] <;> exact ht
  have hs : swap292 x + (swap292 c)ᴴ = swap292 (x+star c) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [swap292]
  rw [squeeze,denom292,inv292 hd,hr,inv292 ht0,hs]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diag292,swap292,div_eq_mul_inv] <;> field_simp


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.swap292
#print axioms Erdos366.Skeleton.Neutral.diag292
#print axioms Erdos366.Skeleton.Neutral.sym292
#print axioms Erdos366.Skeleton.Neutral.ne292
#print axioms Erdos366.Skeleton.Neutral.inv292
#print axioms Erdos366.Skeleton.Neutral.denom292
#print axioms Erdos366.Skeleton.Neutral.residual292
#print axioms Erdos366.Skeleton.Neutral.shift292
#print axioms Erdos366.Skeleton.Neutral.move292
#print axioms Erdos366.Skeleton.Neutral.squeeze292
