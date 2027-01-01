import H57Definition
namespace Erdos366.Hermite
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

open MvPolynomial
variable {n : Type} [Fintype n] {R S : Type} [CommRing R] [CommRing S]
  [Algebra ℚ R] [Algebra ℚ S]

/-- The generator and truncated series use rational constants. All
operations on y and Z are ring operations even for polynomial inputs. -/
def linearR (y : n → R) : MvPolynomial n R :=
  ∑ i, X i * C (y i)

def generatorR (b : ℕ) (y : n → R) (Z : Matrix n n R) : MvPolynomial n R :=
  linearR y - C (algebraMap ℚ R ((2 * (b : ℚ))⁻¹)) * ∑ i, X i * ∑ j, C (Z i j) * X j

def truncR (g : MvPolynomial n R) (N : ℕ) : MvPolynomial n R :=
  ∑ j ∈ Finset.range N, C (algebraMap ℚ R ((j.factorial : ℚ)⁻¹)) * g^j

/-- Spectral 4112–4114 over a commutative rational algebra.
The cutoff includes all powers through the total degree of k. -/
def hermiteR (b : ℕ) (y : n → R) (Z : Matrix n n R) (k : n →₀ ℕ) : R :=
  ((∏ i, (k i).factorial : ℕ) : R) *
    (truncR (generatorR b y Z) ((∑ i, k i) + 1)).coeff k

variable (f : R →+* S) (b : ℕ) (y : n → R) (Z : Matrix n n R) (k : n →₀ ℕ)

theorem generatorR_map :
    MvPolynomial.map f (generatorR b y Z) = generatorR b (f ∘ y) (Z.map f) := by
  simp only [generatorR,linearR,map_sub,map_sum,map_mul,map_X,map_C,RingHom.map_rat_algebraMap,
    Matrix.map_apply,Function.comp_apply]

omit [Fintype n] in
theorem truncR_map (g : MvPolynomial n R) (N : ℕ) :
    MvPolynomial.map f (truncR g N) = truncR (MvPolynomial.map f g) N := by
  simp only [truncR,map_sum,map_mul,map_pow,RingHom.map_rat_algebraMap]

theorem hermiteR_map : f (hermiteR b y Z k) = hermiteR b (f ∘ y) (Z.map f) k := by
  rw [hermiteR,hermiteR,map_mul,map_natCast, ← coeff_map,truncR_map,generatorR_map]

theorem generatorR_constant : constantCoeff (generatorR b y Z) = 0 := by
  simp [generatorR,linearR,-RingHom.map_rat_algebraMap]

theorem hermiteR_zero : hermiteR b y Z 0 = 1 := by
  simp [hermiteR,truncR,-RingHom.map_rat_algebraMap]

end
end Erdos366.Hermite
