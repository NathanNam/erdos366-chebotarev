import H57Average
namespace Erdos366.Hermite
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
open Erdos366.Phase Filter
open Matrix Erdos366.Change Erdos366.Noise
open scoped Matrix.Norms.L2Operator
variable {ι n S : Type} [Fintype ι] [Fintype n] [DecidableEq n]
variable (ρ : ι → ℝ)
variable (l : List (SignalNode ι S n)) (e k : n → ι) (p : n → ℝ)


variable [Fintype S] [DecidableEq ι] [Nonempty S]
variable {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]

/-- The analytic estimate required in Spectral 5.7(i), given the
pointwise score approximation. One continuous majorant is fixed before
choosing y,Z. Actual polynomial inputs with the required score and
the map in 5.7(ii) are separate construction problems. -/
theorem source_norm (hk : Function.Injective k) (hp : ∀ i, 0 ≤ p i)
    (w : NumberField.FinitePlace K) (σ : K →+* ℂ) {η : ℝ} (hη : 0 < η) :
    let τ := σ.comp (atPlace w).subtype
    ∃ (P : MvPolynomial ι (atPlace w)) (R₀ : ℝ), MvPolynomial.constantCoeff P = 0 ∧
      ∀ᶠ b : ℕ in atTop, ∀ M ≥ R₀,
        (∀ s x, ContinuousOn (major ρ l e k p τ P η b s x) (region ρ M)) ∧
        (∀ t ∈ region ρ M, value τ P t.1 t.2 ≠ 0) ∧
        (∀ t ∈ region ρ M, ∀ s x c (y : n → ℂ) (Z : Matrix n n ℂ),
          Z.IsSymm → ‖secondScale c Z‖ < 1 →
          Q (secondScale c Z) (firstScale c y) / 2 ≤ ideal ρ l e k p s x t.1 / 2 + η / 3 →
          cost c b y Z (value τ P t.1 t.2) ≤ major ρ l e k p τ P η b s x t) ∧
        (∀ t ∈ region ρ M, ∀ {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
          (pr : J → Nat.Primes) {F : Type} [Field F] (κ : F →+* ℂ) (u : J → F),
          (∀ i, IsPrimitiveRoot (u i) (gridSize b (pr i) - 1)) →
          let v := alphabet (gridSize b ∘ pr) (fun i => κ (u i))
          rmean (fun s => rmean fun a => major ρ l e k p τ P η b s (v ∘ a) t)
            ≤ b * ((∑ i, p i)/2 + (l.map nodeB).sum + η)) := by
  intro τ
  have hd : 0 < η/3 := by positivity
  obtain ⟨P,R₀,h0,_,_,hlog,ha⟩ := phase_cancel ρ l e k p hk hp w σ hd
  refine ⟨P,R₀,h0,?_⟩
  filter_upwards [ha, small_remainder (Fintype.card n) hd] with b hb hr
  intro M hM
  have hv : ∀ t ∈ region ρ M, value τ P t.1 t.2 ≠ 0 :=
    fun t ht => (hlog M hM _ ht.2 _ (torus_subset ρ ht.1)).1
  refine ⟨fun s x => major_continuous ρ l e k p τ P η b s x M hv,hv,?_,?_⟩
  · intro t ht s x c y Z hs hn hQ
    exact cost_bound c b y Z hr.1 hs hn _ (hv t ht) hQ hr.2
  intro t ht J _ _ _ pr F _ κ u hu v
  have h := (abs_lt.mp (hb M hM _ ht.2 _ ht.1 pr κ u hu).1).2
  rw [major_average]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  dsimp only [v]
  linarith only [h]

end
end Erdos366.Hermite
