import E57Transfer
import Q58Boundary
namespace Erdos366.Edge
open Matrix Erdos366.Change
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
variable {n : Type} [Fintype n] [DecidableEq n]

variable {E : Type} {U L G K : Matrix n n ℂ}
open scoped MatrixOrder ComplexOrder
variable (gp : G.PosDef) (ks : K.IsSymm)
  (pd : (G - Kᴴ * (G.map star)⁻¹ * K).PosDef)
  (gu : G = Uᴴ⁻¹ * U⁻¹) (gl : Lᴴ * L = G - Kᴴ * (G.map star)⁻¹ * K)
  (a : n → ℂ) (r : E → Matrix n n ℂ) (z : E)
  (L' : Matrix n n ℂ) (hl' : IsUnit L'.det)

include hl' in
/-- One edge of the existing matrix recursion, in the coordinates
s = (L')⁻¹W. The previous L and U are units by the node factor theorem. -/
theorem transfer_node (d : Stage n) (hd : ‖d.X‖ < 1) (hr : (r z)ᴴ * r z ≤ 1) :
    let Λ := r z
    let C := Uᵀ * K * U
    let X := Λ * d.X * Λᵀ
    let B := d.X * Λᵀ * (1 + C * X)⁻¹
    let s := L'⁻¹ *ᵥ d.W
    L⁻¹ *ᵥ (step (from_factors r gp ks pd gu gl a) (turned Λ d)).W =
      a + (U * Λ * L' - U * Λ * (B * C) * Λ * L') *ᵥ s +
        (-(U * Λ * B * C * U⁻¹)) *ᵥ a + (U * Λ * B * (U⁻¹).map star) *ᵥ star a := by
  intro Λ C X B s
  obtain ⟨_,hc,ht⟩ := node_factors gp ks pd gu gl
  have hunit := t_unit hc ht
  have hl : IsUnit L := isUnit_of_mul_isUnit_left hunit
  have hu : IsUnit U := isUnit_of_mul_isUnit_right hunit
  have hx : ‖X‖ < 1 := rotate_strict hd hr
  have hL : L⁻¹ * (L * U) = U := by rw [← Matrix.mul_assoc, inv_left hl, one_mul]
  have hs : Λ *ᵥ d.W = (Λ * L') *ᵥ s := by
    dsimp only [s]
    rw [mulVec_mulVec, Matrix.mul_assoc, mul_nonsing_inv _ hl', mul_one]
  let h := U⁻¹ *ᵥ a
  change L⁻¹ *ᵥ (((L * U) * (1 + X * C)⁻¹) *ᵥ
    (Λ *ᵥ d.W + h + X *ᵥ star h)) = _
  rw [mulVec_mulVec, ← Matrix.mul_assoc, hL, ← mulVec_mulVec, hs]
  exact transfer_coeffs U Λ L' d.X C s a ((isUnit_iff_isUnit_det U).mp hu) hx hc

variable [NormedAddCommGroup E] [NormedSpace ℂ E]

include hl' in
/-- Spectral 4357–4374 for the actual tail-first run. A suffix of
admissible rotations supplies the strict input bound for this edge. -/
theorem transfer_run (w : n → ℂ) (ds : List (Node E n))
    (hd : ∀ d ∈ ds, Admissible d.rot z) (hr : Admissible r z) :
    let d := run w z ds
    let Λ := r z
    let C := Uᵀ * K * U
    let X := Λ * d.X * Λᵀ
    let B := d.X * Λᵀ * (1 + C * X)⁻¹
    let s := L'⁻¹ *ᵥ d.W
    L⁻¹ *ᵥ (run w z (from_factors r gp ks pd gu gl a :: ds)).W =
      a + (U * Λ * L' - U * Λ * (B * C) * Λ * L') *ᵥ s +
        (-(U * Λ * B * C * U⁻¹)) *ᵥ a + (U * Λ * B * (U⁻¹).map star) *ᵥ star a := by
  rw [run]
  exact transfer_node gp ks pd gu gl a r z L' hl' (run w z ds)
    (regular_run w hd).2.1.2 hr.2

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
include hl' in
theorem transfer_tail :
    L'⁻¹ *ᵥ (run (L' *ᵥ a) z []).W = a := by
  simp only [run, mulVec_mulVec, nonsing_inv_mul _ hl', one_mulVec]
end
end Erdos366.Edge

