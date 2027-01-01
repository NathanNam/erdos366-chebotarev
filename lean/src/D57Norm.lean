import D57Ceiling
import D57Plan
namespace Erdos366.Score
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Matrix Erdos366.Head Erdos366.Chain Erdos366.Edge Erdos366.Phase Erdos366.Change Erdos366.Noise
open scoped Matrix.Norms.L2Operator
variable {ι n R : Type} [Fintype n] [DecidableEq n] [CommRing R]

open Filter Topology
open Erdos366.Hermite
open MvPolynomial
variable {E : Type} [Field E] (c : ℝ) (b : ℕ)

/-- The norm after evaluating all entries, including the source penalties. -/
def weighted (A : (n → Fin (b^2)) → MvPolynomial (Option ι) E)
    (f : E →+* ℂ) (t : (ι → ℂ) × ℂ) : ℝ :=
  frobenius fun j : n → Fin (b^2) =>
    (Real.exp (-(b : ℝ) * ∑ i, penalty c ((j i).val / (b : ℝ))) : ℂ) *
      eval₂ f (Option.elim' t.2 t.1) (A j)

variable [Algebra ℚ E]
theorem weighted_pos (s : R →+* E) (P : MvPolynomial ι R)
    (y : n → MvPolynomial (Option ι) E) (Z : Matrix n n (MvPolynomial (Option ι) E))
    (τ : R →+* ℂ) (f : E →+* ℂ) (t : (ι → ℂ) × ℂ) (hs : f.comp s = τ)
    (hb : 2 ≤ b) (hv : value τ P t.1 t.2 ≠ 0) :
    0 < weighted c b (deform s P b y Z) f t := by
  let ev := eval₂ f (Option.elim' t.2 t.1)
  have h : weighted c b (deform s P b y Z) f t =
      frobenius (fun j => value τ P t.1 t.2 ^ b * array c b (ev ∘ y) (Z.map ev) j) := by
    unfold weighted
    congr 1
    funext j
    rw [deform_eval s P b y Z τ f t.1 t.2 hs,mul_left_comm]
    rfl
  rw [h,frob_mul]
  exact mul_pos (norm_pos_iff.mpr (pow_ne_zero _ hv))
    (frob_pos (array_nonzero c b _ _ hb))

/-- The errors from the score and the logarithm each cost at most η/6.
The Hermite remainder has room for η/3. -/
theorem cost_ceiling (y : n → ℂ) (Z : Matrix n n ℂ) {v : ℂ} {q h η : ℝ}
    (hb : 2 ≤ b) (hs : Z.IsSymm) (hn : ‖secondScale c Z‖ < 1)
    (hv : v ≠ 0) (hq : |Q (secondScale c Z) (firstScale c y) / 2 - q / 2| < η/6)
    (hlog : |Real.log ‖v‖ + h/2| < η/6)
    (hr : (Fintype.card n : ℝ) * (1 + 2 * Real.log b) ≤ b * (η/3)) :
    Q (secondScale c Z) (firstScale c y) / 2 + Real.log ‖v‖ < (q-h)/2 + η/3 ∧
    cost c b y Z v ≤ b * ((q-h)/2 + 2*η/3) := by
  have hp : Q (secondScale c Z) (firstScale c y) / 2 + Real.log ‖v‖ < (q-h)/2 + η/3 := by
    linarith only [(abs_lt.mp hq).2, (abs_lt.mp hlog).2]
  refine ⟨hp,?_⟩
  rw [cost,frob_mul,Real.log_mul (norm_ne_zero_iff.mpr (pow_ne_zero _ hv))
    (frob_pos (array_nonzero c b y Z hb)).ne',norm_pow,Real.log_pow]
  linarith only [hermite_norm c b y Z hb hs hn,hr,
    mul_le_mul_of_nonneg_left hp.le (Nat.cast_nonneg b)]
end
end Erdos366.Score
