import J57Source
namespace Erdos366.Head
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Matrix Erdos366.Chain Erdos366.Edge Erdos366.Phase Erdos366.Change Erdos366.Noise
open scoped Matrix.Norms.L2Operator
variable {ι n R : Type} [Fintype n] [DecidableEq n] [CommRing R]

def valueY (v : n → ℂ) (B : Matrix n n ℂ) (q r : n → ℂ) (D : ℂ) : n → ℂ :=
  diagonal v *ᵥ (q + (1-D) • (B *ᵥ q)) + (1-D) • r

def valueZ (Z : Matrix n n ℂ) (D : ℂ) : Matrix n n ℂ := (1-D) • Z

variable [Fintype ι] (ρ : ι → ℝ) (T : Matrix n n ℂ)
  (bs : List (Link ι n)) (e : n → ι) (μ : ℕ → n → ℂ) (c : ℝ)

def state (z : ι → ℂ) (a : ℕ → n → ℂ) (u : n → ℂ) : Stage n :=
  target (T *ᵥ u) (circuit ρ (a - μ) bs) (rotateRow ρ e) z

def offset (z : ι → ℂ) : n → ℂ :=
  (Real.exp c : ℂ) • (state ρ T bs e μ z 0 0).W

def tensor (z : ι → ℂ) : Matrix n n ℂ :=
  (Real.exp (2*c) : ℂ) • (state ρ T bs e μ z 0 0).X

def Covers (σ : R →+* ℂ) (δ : ℝ) (r : n → MvPolynomial ι R)
    (Z : Matrix n n (MvPolynomial ι R)) : Prop :=
  (∀ i, MvPolynomial.constantCoeff (r i) = 0) ∧
  (∀ i j, MvPolynomial.constantCoeff (Z i j) = 0) ∧ Z.IsSymm ∧
  ∀ z ∈ disk ρ,
    (∀ i, ‖MvPolynomial.eval₂ σ z (r i) - offset ρ T bs e μ c z i‖ < δ) ∧
    (∀ i j, ‖MvPolynomial.eval₂ σ z (Z i j) - tensor ρ T bs e μ c z i j‖ < δ)
end
end Erdos366.Head
