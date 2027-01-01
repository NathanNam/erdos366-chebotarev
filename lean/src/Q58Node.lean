import Q58Factor
import Q58Translation
namespace Erdos366.Change
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {n : Type} [Fintype n] [DecidableEq n]
variable {C X T U A B Y : Matrix n n ℂ}

open scoped MatrixOrder ComplexOrder
variable {G K L : Matrix n n ℂ}

def shift (X : Matrix n n ℂ) (W h : n → ℂ) := W + h + X *ᵥ star h

/-- Only the fixed input h is conjugated. The other appearances of
the incoming variables are complex linear or rational. -/
def increment (C X : Matrix n n ℂ) (W h : n → ℂ) : ℂ :=
  star h ⬝ᵥ (W + W + h + X *ᵥ star h) -
    shift X W h ⬝ᵥ (C * (denom X C)⁻¹) *ᵥ shift X W h

theorem at_node (cs : C.IsSymm) (xs : X.IsSymm)
    (hc : ‖C‖ < 1) (hx : ‖X‖ < 1) (ht : Tᴴ * T = 1 - Cᴴ * C)
    (W h : n → ℂ) :
    IsUnit (denom X C) ∧ (squeeze T X C).IsSymm ∧ ‖squeeze T X C‖ < 1 ∧
    Q (squeeze T X C) (moved T X C (shift X W h)) = Q X W + (increment C X W h).re := by
  obtain ⟨hj,hs,hy,hq⟩ := lemma_5_8 (shift X W h) cs xs hc hx ht
  refine ⟨hj,hs,hy,hq.trans ?_⟩
  unfold shift increment
  rw [translate xs hx,Complex.sub_re,← add_sub_assoc]
  rfl

theorem increment_zero (C : Matrix n n ℂ) (h : n → ℂ) :
    increment C 0 0 h = star h ⬝ᵥ h - h ⬝ᵥ C *ᵥ h := by
  simp [increment,shift,denom]

/-- Spectral 4254–4257. The original Hermitian and symmetric
forms reappear when the incoming pair is zero. -/
theorem node_zero (gp : G.PosDef) (gu : G = Uᴴ⁻¹ * U⁻¹) (K : Matrix n n ℂ) (a : n → ℂ) :
    increment (Uᵀ * K * U) 0 0 (U⁻¹ *ᵥ a) = star a ⬝ᵥ G *ᵥ a - a ⬝ᵥ K *ᵥ a := by
  obtain ⟨hu,_,_⟩ := normalize gp gu
  rw [increment_zero]
  congr 1
  · rw [gu,← mulVec_mulVec, dotProduct_mulVec (star a),star_mulVec,conjTranspose_nonsing_inv]
  rw [← mulVec_mulVec,mulVec_mulVec a U U⁻¹,inv_right hu,one_mulVec,
    ← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose,mulVec_mulVec,inv_right hu,one_mulVec]

theorem node_value (gp : G.PosDef) (ks : K.IsSymm)
    (pd : (G - Kᴴ * (G.map star)⁻¹ * K).PosDef)
    (gu : G = Uᴴ⁻¹ * U⁻¹) (gl : Lᴴ * L = G - Kᴴ * (G.map star)⁻¹ * K) (a : n → ℂ) :
    let C := Uᵀ * K * U
    let T := L * U
    Q (squeeze T 0 C) (moved T 0 C (U⁻¹ *ᵥ a)) =
      (star a ⬝ᵥ G *ᵥ a).re - (a ⬝ᵥ K *ᵥ a).re := by
  obtain ⟨cs,hc,ht⟩ := node_factors gp ks pd gu gl
  have h := (at_node cs (X := 0) (by simp [IsSymm]) hc (by simp) ht 0 (U⁻¹ *ᵥ a)).2.2.2
  rw [node_zero gp gu,Complex.sub_re,Q_zero] at h
  simpa [shift] using h

end
end Erdos366.Change
