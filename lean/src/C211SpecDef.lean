import U211Realize

namespace Erdos366.Prices.Cut
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Gauss
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {K ν X : Type} [Field K]

/-- The old variables are indexed by some, the new variable D by none. -/
def extend (d : ν →₀ ℕ) (b : ℕ) : Option ν →₀ ℕ := d.optionElim b

@[simp] theorem extend_none (d : ν →₀ ℕ) (b : ℕ) : extend d b none = b := by
  simp [extend]

@[simp] theorem extend_some (d : ν →₀ ℕ) (b : ℕ) (j : ν) :
    extend d b (some j) = d j := by
  simp [extend]

/-- Collect coefficients of D in the old polynomial ring, then evaluate D at one. -/
def atOne (S : X → MvPolynomial (Option ν) K) : X → MvPolynomial ν K :=
  fun x => Polynomial.eval 1 (MvPolynomial.optionEquivLeft K ν (S x))

end
end Erdos366.Prices.Cut
