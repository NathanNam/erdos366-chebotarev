import SK292End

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

local notation "size[" n "]" => 2*((n:ℕ)+1)

def local294 (c h k : ℂ) := (Erdos366.Change.increment (swap292 c) 0 0 ![h,k]).re

theorem isolated294 (c h k : ℂ) :
    local294 c h k = ‖h‖^2 + ‖k‖^2 - 2*(c*h*k).re := by
  have he : Erdos366.Change.increment (swap292 c) 0 0 ![h,k] =
      star h*h + star k*k - (c*h*k+c*h*k) := by
    rw [increment_zero]
    simp [swap292,dotProduct,Fin.sum_univ_two]
    ring
  rw [local294,he,Complex.sub_re,Complex.add_re,Complex.add_re,
    Complex.star_def,Complex.conj_mul',Complex.conj_mul',
    ← Complex.ofReal_pow,← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_re,two_mul]

theorem input294 (x u v : ℂ) (hx : ‖x‖ < 1) :
    ‖u‖*‖v‖ ≤ Q (swap292 x) ![u,v] := by
  have hd : 0 < 1-‖x‖^2 := sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg _)).mpr hx)
  have hr := Complex.re_le_norm (star x*u*v)
  rw [norm_mul,norm_mul,norm_star] at hr
  rw [swap292,pairQ241 _ _ _ hx]
  apply (le_div_iff₀ hd).mpr
  nlinarith only [hr,sq_nonneg (‖u‖-‖v‖),
    mul_nonneg (sq_nonneg (1-‖x‖)) (mul_nonneg (norm_nonneg u) (norm_nonneg v))]

theorem square294 (c h k : ℂ) :
    ‖star h-c*k‖^2 = ‖h‖^2 + ‖c‖^2*‖k‖^2 - 2*(c*h*k).re := by
  have he : (star h * star (c*k)).re = (c*h*k).re := by
    rw [← star_mul,Complex.star_def,Complex.conj_re,show c*k*h = c*h*k by ring]
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,norm_star,norm_mul,mul_pow]
  rw [Complex.star_def] at he
  rw [Complex.star_def,he]

theorem output294 (c h k : ℂ) (hc : ‖c‖ < 1) :
    ‖star h-c*k‖*‖star k-c*h‖ ≤ local294 c h k := by
  have hr := sq_nonneg (‖star h-c*k‖-‖star k-c*h‖)
  have hh := square294 c h k
  have hk := square294 c k h
  rw [show c*k*h=c*h*k by ring] at hk
  rw [isolated294]
  nlinarith only [hr,hh,hk,
    mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg c) hc.le (n:=2)))
      (add_nonneg (sq_nonneg ‖h‖) (sq_nonneg ‖k‖))]

theorem numerator294 (c x u v h k : ℂ) (hc : ‖c‖ < 1) (hx : ‖x‖ < 1) :
    ‖x*(star h-c*k)*(star k-c*h) - c*u*v‖ ≤
      Q (swap292 x) ![u,v] + local294 c h k := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_mul,norm_mul,add_comm]
  refine add_le_add (le_trans ?_ (input294 _ _ _ hx)) (le_trans ?_ (output294 _ _ _ hc))
  · exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hc.le) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hx.le) (norm_nonneg _)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.local294
#print axioms Erdos366.Skeleton.Neutral.isolated294
#print axioms Erdos366.Skeleton.Neutral.input294
#print axioms Erdos366.Skeleton.Neutral.square294
#print axioms Erdos366.Skeleton.Neutral.output294
#print axioms Erdos366.Skeleton.Neutral.numerator294
