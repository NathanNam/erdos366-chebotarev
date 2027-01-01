import SK1481End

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


open Real Finset Erdos366.Register
set_option maxHeartbeats 4000000
set_option maxRecDepth 29000

variable {a b y Z h : ℝ} {M N : ℕ}

theorem radical1482 (hy : 0 < y) (hb : 0 ≤ b) (hu : b ≤ y/a)
    (hz : Z^2 ≤ 2*y^2) :
    sqrt (2*Z^2+b^2) ≤ y*sqrt (4+(a⁻¹)^2) := by
  apply (sqrt_le_iff).mpr
  constructor
  · positivity
  rw [mul_pow,sq_sqrt (by positivity)]
  have hs := pow_le_pow_left₀ hb hu 2
  rw [div_eq_mul_inv,mul_pow] at hs
  linarith only [hs,hz]

theorem exponent1482 (hy : 0 < y) (ha : 0 < a) (hb : 0 ≤ b) (hu : b ≤ y/a)
    (hz : Z^2 ≤ 2*y^2) (he : Z^2 = y^2+a*b*y) (hp : 0 < Z)
    (hh : 0 ≤ h) (hle : h ≤ b) :
    (y^2+h*(sqrt (2*Z^2+h^2)+h))/Z^2 - 1 ≤
      weight1481 a b y Z * theta1481 a := by
  have h₁ := sublist803 (Z:=Z) hh hle
  have h₂ := add_le_add (radical1482 hy hb hu hz) hu
  rw [div_eq_mul_inv] at h₂
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h₂ hb)
  have hr : weight1481 a b y Z * theta1481 a =
      (b*y*(sqrt (4+(a⁻¹)^2)+a⁻¹-a))/Z^2 := by
    unfold weight1481 theta1481
    field_simp
  rw [hr,div_sub_one (pow_pos hp 2).ne']
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith only [he,h₃]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.radical1482
#print axioms Erdos366.Skeleton.Neutral.exponent1482
