import Q58Fixed
import Mathlib.Tactic.Linarith

namespace Erdos366.Change
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option autoImplicit false

variable {n : Type} [Fintype n] [DecidableEq n] {X : Matrix n n ℂ}

theorem Q_zero (W : n → ℂ) : Q 0 W = (star W ⬝ᵥ W).re :=
  Q_eq (by simp) (by rw [zero_mulVec, add_zero])

/-- Spectral 4174–4180. Symmetry in the bilinear term and conjugacy
in the linear term give the real cross term of the translated form. -/
theorem translate (xs : X.IsSymm) (hx : ‖X‖ < 1) (W h : n → ℂ) :
    Q X (W + h + X *ᵥ star h) = Q X W + (star h ⬝ᵥ (W + W + h + X *ᵥ star h)).re := by
  obtain ⟨v,hv⟩ := (solution hx W).exists
  have ht : v + h + X *ᵥ star (v + h) = W + h + X *ᵥ star h := by
    rw [star_add, mulVec_add, ← hv, ← add_assoc, add_right_comm v]
  have hs : star v ⬝ᵥ X *ᵥ star h = star h ⬝ᵥ X *ᵥ star v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, xs.eq, dotProduct_comm]
  have hr : (star v ⬝ᵥ h).re = (star h ⬝ᵥ v).re := by
    rw [Matrix.star_dotProduct, Complex.star_def, Complex.conj_re]
  have hc : (star v ⬝ᵥ h).re + (star v ⬝ᵥ X *ᵥ star h).re = (star h ⬝ᵥ W).re := by
    rw [hr, hs, ← hv, dotProduct_add, Complex.add_re]
  rw [Q_eq hx ht, Q_eq hx hv]
  simp only [star_add, add_dotProduct, dotProduct_add, Complex.add_re]
  linarith only [hc]

end
end Erdos366.Change
