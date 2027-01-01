import U211Integral

namespace Erdos366.Prices.Torus
open NumberField
noncomputable section
set_option autoImplicit false

variable {K A X ν : Type} [Field K] [Field A]

/-- Read a polynomial tensor over the ring of integers as one over its field. -/
def fromIntegers (P : X → MvPolynomial ν (𝓞 K)) : X → MvPolynomial ν K :=
  MvPolynomial.map (algebraMap (𝓞 K) K) ∘ P

theorem fromIntegers_ne {P : X → MvPolynomial ν (𝓞 K)} (hP : P ≠ 0) :
    fromIntegers P ≠ 0 :=
  map_ne_zero _ RingOfIntegers.coe_injective hP

theorem fromIntegers_integral (P : X → MvPolynomial ν (𝓞 K)) :
    ∀ x d, IsIntegral ℤ ((fromIntegers P x).coeff d) := by
  intro x d
  rw [fromIntegers, Function.comp_apply, MvPolynomial.coeff_map]
  exact ((P x).coeff d).property

/-- The torus evaluations in all complex embeddings are unchanged. -/
theorem fromIntegers_eval (P : X → MvPolynomial ν (𝓞 K)) (σ : K →+* ℂ) (z : ν → ℂ) (x : X) :
    MvPolynomial.eval₂ σ z (fromIntegers P x) =
      MvPolynomial.eval₂ (σ.comp (algebraMap (𝓞 K) K)) z (P x) :=
  MvPolynomial.eval₂_map _ _ _ _

theorem fromIntegers_map (i : K →+* A) (P : X → MvPolynomial ν (𝓞 K)) :
    MvPolynomial.map i ∘ fromIntegers P =
      MvPolynomial.map (i.comp (algebraMap (𝓞 K) K)) ∘ P := by
  funext x
  simp only [fromIntegers, Function.comp_apply, MvPolynomial.map_map]

/-- Directly embed the source tensor in the coefficient field, for
example the algebraic closure of the rationals used by the laws. -/
theorem fromIntegers_embedded (i : K →+* A) (P : X → MvPolynomial ν (𝓞 K)) (hP : P ≠ 0) :
    let T := MvPolynomial.map (i.comp (algebraMap (𝓞 K) K)) ∘ P
    T ≠ 0 ∧ ∀ x d, IsIntegral ℤ ((T x).coeff d) := by
  dsimp only
  rw [← fromIntegers_map]
  exact ⟨map_ne_zero i i.injective (fromIntegers_ne hP),
    map_integral i (fromIntegers P) (fromIntegers_integral P)⟩

end
end Erdos366.Prices.Torus
