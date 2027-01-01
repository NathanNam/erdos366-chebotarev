import H57Scale
import H57Entry
import H57Frob
namespace Erdos366.Hermite
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n]
open Matrix Erdos366.Change
open scoped Matrix.Norms.L2Operator
variable (c : ℝ) (b : ℕ) (y : n → ℂ) (Z : Matrix n n ℂ)
variable (hb : 2 ≤ b) (hs : Z.IsSymm) (hn : ‖secondScale c Z‖ < 1)


include hb hs hn in
theorem weighted_coefficient (k : n →₀ ℕ) :
    ‖eCoeff (generator b y Z) k‖ *
        (∏ i, (Real.sqrt (k i) / (Real.exp c / Real.sqrt b)) ^ k i) ≤
      Real.exp ((b : ℝ) * Q (secondScale c Z) (firstScale c y) / 2 +
        (∑ i, (k i : ℝ)) / 2) := by
  apply exp_coeff_bound _ (generator_constant b y Z) k
    (fun i => Real.sqrt (k i) / (Real.exp c / Real.sqrt b)) (fun _ => by positivity)
  intro z hz
  rw [rescale_exp c b y Z hb z]
  have h := gaussian_bound (firstScale c y)
    (((Real.exp c / Real.sqrt b : ℝ) : ℂ) • z) (secondScale c Z) (hs.smul _) hn b
  rw [scaled_sum c b hb k z hz, add_div] at h
  exact h

def penalized (k : n →₀ ℕ) : ℂ :=
  (Real.exp (-(b : ℝ) * ∑ i, penalty c (k i / (b : ℝ))) : ℂ) * hermite b y Z k

omit [DecidableEq n] in
theorem penalized_origin : penalized c b y Z 0 = 1 := by
  simp [penalized,hermite_zero,penalty]

include hb hs hn in
theorem penalized_bound (k : n →₀ ℕ) (hk : ∀ i, k i < b ^ 2) :
    ‖penalized c b y Z k‖ ≤
      Real.exp ((b : ℝ) * Q (secondScale c Z) (firstScale c y) / 2) *
        (Real.exp 1 * (b : ℝ)) ^ Fintype.card n :=
  entry_bound c b hb k hk _ _ (weighted_coefficient c b y Z hb hs hn k)

def indexOf (j : n → Fin (b^2)) : n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (j i).val

def array (j : n → Fin (b^2)) : ℂ := penalized c b y Z (indexOf b j)

omit [DecidableEq n] in
include hb in
theorem array_nonzero : ∃ j, array c b y Z j ≠ 0 := by
  let j : n → Fin (b^2) := fun _ => ⟨0,pow_pos (show 0 < b by omega) 2⟩
  have he : indexOf b j = 0 := Finsupp.ext fun _ => rfl
  refine ⟨j,?_⟩
  rw [array,he,penalized_origin]
  exact one_ne_zero

def frobenius {α : Type} [Fintype α] (a : α → ℂ) := Real.sqrt (∑ i, ‖a i‖^2)

include hb hs hn in
/-- Spectral eq:A4-norm with an explicit remainder uniform in y and Z. -/
theorem hermite_norm :
    Real.log (frobenius (array c b y Z)) ≤
      (b : ℝ) * Q (secondScale c Z) (firstScale c y) / 2 +
        Fintype.card n * (1 + 2 * Real.log b) := by
  exact frob_bound b hb _ (array c b y Z)
    (fun j => penalized_bound c b y Z hb hs hn (indexOf b j) (fun i => (j i).isLt))
    (array_nonzero c b y Z hb)

end
end Erdos366.Hermite
