import Q58Defect
import Q58Symm
import Q58Score
import Q58Norm
namespace Erdos366.Change
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {n : Type} [Fintype n] [DecidableEq n]
variable {C X T U A B Y : Matrix n n ℂ}

/-- Spectral, Lemma 5.8, lines 4190–4203. The norm is the Euclidean
operator norm. The last product uses ordinary transpose, without conjugation. -/
theorem lemma_5_8 (W : n → ℂ) (cs : C.IsSymm) (xs : X.IsSymm)
    (hc : ‖C‖ < 1) (hx : ‖X‖ < 1) (ht : Tᴴ * T = 1 - Cᴴ * C) :
    IsUnit (1 + X * C) ∧
    (T * (1 + X * C)⁻¹ * (X + Cᴴ) * (T.map star)⁻¹).IsSymm ∧
    ‖T * (1 + X * C)⁻¹ * (X + Cᴴ) * (T.map star)⁻¹‖ < 1 ∧
    Q (T * (1 + X * C)⁻¹ * (X + Cᴴ) * (T.map star)⁻¹)
        ((T * (1 + X * C)⁻¹) *ᵥ W) =
      Q X W - (W ⬝ᵥ (C * (1 + X * C)⁻¹) *ᵥ W).re := by
  have hut := t_unit hc ht
  have hj : IsUnit (denom X C) := j_unit hx hc
  have hy := strict_image hx (hut.mul (inv_unit hj)) (defect cs ht hut hj)
  exact ⟨hj,symmetric_squeeze xs cs ht hut hj,hy,real_change xs cs ht hut hj hx hy W⟩

end
end Erdos366.Change
