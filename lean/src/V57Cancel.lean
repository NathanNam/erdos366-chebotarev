import V57Target
import V57Phi
import V57Log
namespace Erdos366.Phase
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Matrix Erdos366.Change Erdos366.Noise
open scoped Matrix.Norms.L2Operator
variable {ι n S : Type} [Fintype ι] [Fintype n] [DecidableEq n]
variable (ρ : ι → ℝ)
variable (l : List (SignalNode ι S n)) (e k : n → ι) (p : n → ℝ)
variable [Fintype S] [DecidableEq ι]
variable {R : Type} [CommRing R] (τ : R →+* ℂ)

def value (P : MvPolynomial ι R) (z : ι → ℂ) (d : ℂ) :=
  MvPolynomial.eval₂ τ (Option.elim' d z) (phi P)

theorem cancel (hd : DenseRange τ) {η : ℝ} (hη : 0 < η) :
    ∃ (P : MvPolynomial ι R) (R₀ : ℝ), MvPolynomial.constantCoeff P = 0 ∧
      ∀ M ≥ R₀, ∀ d : ℂ, ‖d‖ ≤ Real.exp (-M) → ∀ z ∈ disk ρ,
        value τ P z d ≠ 0 ∧ |Real.log ‖value τ P z d‖ + (H ρ l e k p z).re / 2| < η := by
  obtain ⟨u,hu,R₀,h⟩ := log_control (disk_compact ρ) (H_continuous ρ l e k p) hη
  obtain ⟨P,h0,hP⟩ := H_approx ρ l e k p τ hd hu
  refine ⟨P,R₀,h0,?_⟩
  intro M hM d hd' z hz
  rw [value,phi_eval]
  exact h _ hP M hM d hd' z hz

theorem cancel_errors {a t B h x η : ℝ} (h1 : |a-(t+2*B+h)| < η)
    (h2 : |x+h/2| < η/2) : |a/2+x-(t/2+B)| < η := by
  rw [abs_lt] at *
  constructor <;> linarith

omit [Fintype ι] [DecidableEq ι] in
theorem log_power (P : MvPolynomial ι R) (z : ι → ℂ) (d : ℂ) (b : ℕ) :
    Real.log ‖MvPolynomial.eval₂ τ (Option.elim' d z) (phi P ^ b)‖ =
      (b : ℝ) * Real.log ‖value τ P z d‖ := by
  rw [MvPolynomial.eval₂_pow, norm_pow, Real.log_pow, value]

end
end Erdos366.Phase
