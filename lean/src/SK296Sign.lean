import SK294End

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


open Finset
open scoped BigOperators
local notation "size[" n "]" => 2*((n:ℕ)+1)
set_option maxHeartbeats 6900000

def perturb296 (h y : ℂ) : Fin 2 → ℂ := ![h+y,h-y]

theorem left296 (c h k y : ℂ) :
    (𝔼 i, local294 c (perturb296 h y i) k) = local294 c h k + ‖y‖^2 := by
  rw [expect_eq_sum_div_card,card_univ,Fintype.card_fin,Fin.sum_univ_two]
  simp only [perturb296,Matrix.cons_val_zero,Matrix.cons_val_one,isolated294,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_add,Complex.normSq_sub,mul_add,mul_sub,
    add_mul,sub_mul,Complex.add_re,Complex.sub_re,Nat.cast_ofNat]
  ring

theorem swap296 (c h k : ℂ) : local294 c h k = local294 c k h := by
  rw [isolated294,isolated294,add_comm,show c*h*k=c*k*h by ring]

theorem noise296 (c h k y w : ℂ) :
    (𝔼 i, 𝔼 j, local294 c (perturb296 h y i) (perturb296 k w j)) =
      local294 c h k + ‖y‖^2 + ‖w‖^2 := by
  rw [expect_comm]
  simp_rw [left296]
  rw [expect_add_distrib,Fintype.expect_const]
  simp_rw [swap296 c h]
  rw [left296,add_right_comm]

/-- Diagonal Hermitian coefficients and a paired symmetric coupling. -/
theorem trace296 (c a b x y z t : ℂ) (hz : ‖z‖ = 1) (ht : ‖t‖ = 1) :
    (𝔼 i, 𝔼 j, local294 c (perturb296 (a*x) (a*z) i) (perturb296 (b*y) (b*t) j)) =
      (‖a‖^2*‖x‖^2 + ‖b‖^2*‖y‖^2 - 2*((c*a*b)*x*y).re) + (‖a‖^2 + ‖b‖^2) := by
  rw [noise296,isolated294,show c*(a*x)*(b*y)=(c*a*b)*x*y by ring]
  simp only [norm_mul,hz,ht,mul_one,mul_pow,add_assoc]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.perturb296
#print axioms Erdos366.Skeleton.Neutral.left296
#print axioms Erdos366.Skeleton.Neutral.swap296
#print axioms Erdos366.Skeleton.Neutral.noise296
#print axioms Erdos366.Skeleton.Neutral.trace296
