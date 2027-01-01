import V57Lift
import V57Dense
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
open Filter
variable [Nonempty S] {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]

/-- Spectral 4324–4348 for the actual phase correction. A single polynomial
works for all subsequent b, M, grid products, phases and noise alphabets.
The average is of the ideal target score before replacing its inputs. -/
theorem phase_cancel (hk : Function.Injective k) (hp : ∀ i, 0 ≤ p i)
    (w : NumberField.FinitePlace K) (σ : K →+* ℂ) {η : ℝ} (hη : 0 < η) :
    let τ := σ.comp (atPlace w).subtype
    ∃ (P : MvPolynomial ι (atPlace w)) (R₀ : ℝ), MvPolynomial.constantCoeff P = 0 ∧
      (∀ {F : Type} [CommRing F] (s : atPlace w →+* F)
          (A : MvPolynomial (Option ι) F) (b : ℕ),
        Polynomial.eval 1 (MvPolynomial.optionEquivLeft F ι
          (MvPolynomial.map s (phi P) ^ b * A)) =
        Polynomial.eval 1 (MvPolynomial.optionEquivLeft F ι A)) ∧
      (∀ d : ℂ, value τ P 0 d = 1) ∧
      (∀ M ≥ R₀, ∀ d : ℂ, ‖d‖ ≤ Real.exp (-M) → ∀ z ∈ disk ρ,
        value τ P z d ≠ 0 ∧ |Real.log ‖value τ P z d‖ + (H ρ l e k p z).re / 2| < η / 2) ∧
      (∀ᶠ b : ℕ in atTop, ∀ M ≥ R₀, ∀ d : ℂ, ‖d‖ ≤ Real.exp (-M) → ∀ z ∈ torus ρ,
        ∀ {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] (pr : J → Nat.Primes)
          {F : Type} [Field F] (κ : F →+* ℂ) (u : J → F),
          (∀ i, IsPrimitiveRoot (u i) (gridSize b (pr i) - 1)) →
          let a := observation ρ l e k p (alphabet (gridSize b ∘ pr) (fun i => κ (u i))) z
          let c := (∑ i, p i)/2 + (l.map nodeB).sum
          |a/2 + Real.log ‖value τ P z d‖ - c| < η ∧
          |(b : ℝ)*(a/2) + Real.log ‖MvPolynomial.eval₂ τ (Option.elim' d z) (phi P ^ b)‖ -
            b*c| < b*η) := by
  intro τ
  obtain ⟨P,R₀,h0,hc⟩ := cancel ρ l e k p τ (integral_dense w σ) (half_pos hη)
  refine ⟨P,R₀,h0,fun s A b => lift_one P s A b,fun d => phi_zero P τ d h0,hc,?_⟩
  filter_upwards [source_uniform ρ l e k p hk hp hη, eventually_gt_atTop 0] with b hb hpos
  intro M hM d hd z hz J _ _ _ pr F _ κ u hu a c
  have he : |a/2 + Real.log ‖value τ P z d‖ - c| < η :=
    cancel_errors (hb z hz pr κ u hu) (hc M hM d hd z (torus_subset ρ hz)).2
  refine ⟨he,?_⟩
  have hb' : (0 : ℝ) < b := by exact_mod_cast hpos
  rw [log_power, ← mul_add, ← mul_sub, abs_mul, abs_of_pos hb']
  exact mul_lt_mul_of_pos_left he hb'

end
end Erdos366.Phase
