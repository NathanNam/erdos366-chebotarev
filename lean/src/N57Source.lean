import N57Phases
namespace Erdos366.Noise
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Erdos366.Change
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {ι n S : Type} [Fintype ι] [Fintype n] [DecidableEq n]
variable (ρ : ι → ℝ)
variable (l : List (SignalNode ι S n)) (e k : n → ι) (p : n → ℝ)
variable [Fintype S] [DecidableEq ι]

variable [Nonempty S]

/-- Spectral 4290–4322, with a finite reference law and an explicit rate.
The matrices are fixed across assignments. The growing noise alphabets
are the products of the complete grids with a duplicated symbol. -/
theorem source_average (hk : Function.Injective k) (hp : ∀ i, 0 ≤ p i) :
    AnalyticOnNhd ℂ (H ρ l e k p) (disk ρ) ∧ H ρ l e k p 0 = 0 ∧
    (∀ z ∈ torus ρ, observation ρ l e k p fourth z =
      (∑ i, p i) + 2 * (l.map nodeB).sum + (H ρ l e k p z).re) ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ b : ℕ, 2 ≤ b → ∀ z ∈ torus ρ,
      ∀ {P : Type} [Fintype P] [DecidableEq P] [Nonempty P] (pr : P → Nat.Primes)
        {K : Type} [Field K] (σ : K →+* ℂ) (w : P → K),
        (∀ i, IsPrimitiveRoot (w i) (gridSize b (pr i) - 1)) →
        |observation ρ l e k p (alphabet (gridSize b ∘ pr) (fun i => σ (w i))) z -
          ((∑ i, p i) + 2 * (l.map nodeB).sum + (H ρ l e k p z).re)| ≤
            2*M*Fintype.card ι / (b : ℝ)^2 := by
  obtain ⟨ha,hz,he,M,hM,hu⟩ := finite_average (tail p) k (family ρ l) (rotateRow ρ e)
    (disk ρ) (family_disk ρ l) (fun _ hx => row_disk ρ e hx) hk (family_zero ρ l) (disk_compact ρ)
  refine ⟨ha,hz,?_,M,hM,?_⟩
  · intro z ht
    exact (he z (family_torus ρ l e ht)).trans (source_value ρ l e k p hp z)
  intro b hb z ht P _ _ _ pr K _ σ w hw
  rw [← source_value ρ l e k p hp z]
  exact hu b hb z (torus_subset ρ ht) (family_torus ρ l e ht) pr σ w hw

open Filter

theorem source_uniform (hk : Function.Injective k) (hp : ∀ i, 0 ≤ p i)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ z ∈ torus ρ,
      ∀ {P : Type} [Fintype P] [DecidableEq P] [Nonempty P] (pr : P → Nat.Primes)
        {K : Type} [Field K] (σ : K →+* ℂ) (w : P → K),
        (∀ i, IsPrimitiveRoot (w i) (gridSize b (pr i) - 1)) →
        |observation ρ l e k p (alphabet (gridSize b ∘ pr) (fun i => σ (w i))) z -
          ((∑ i, p i) + 2 * (l.map nodeB).sum + (H ρ l e k p z).re)| < ε := by
  have h := uniform_average (tail p) k (family ρ l) (rotateRow ρ e)
    (disk ρ) (family_disk ρ l) (fun _ hx => row_disk ρ e hx) hk (family_zero ρ l)
    (disk_compact ρ) hε
  filter_upwards [h] with b hb
  intro z ht P _ _ _ pr K _ σ w hw
  rw [← source_value ρ l e k p hp z]
  exact hb z (torus_subset ρ ht) (family_torus ρ l e ht) pr σ w hw

end
end Erdos366.Noise
