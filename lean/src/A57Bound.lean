import A57Sensor
import A57Labels

namespace Erdos366.Affine
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Matrix MvPolynomial Erdos366.Head Erdos366.Chain Erdos366.Edge Erdos366.Hermite Erdos366.Phase Erdos366.Score

open Erdos366.Change Erdos366.Noise Filter
variable {ι n : Type} [Fintype n] [DecidableEq n]
variable [Fintype ι] (ρ : ι → ℝ) (bs : List (Link ι n)) (e : n → ι)
  (μ : ℕ → n → ℂ) (c : ℝ)
variable {κ F : Type} [Field F] [NumberField F]
  (σ : F →+* ℂ) (v : NumberField.FinitePlace F) (x : κ → ℕ → n → F)

/-- The S threshold is allowed to depend on M but is uniform in the
power degree, the algebraic extension, and the actual assignments. -/
def MapAt (g : Plan ι n v) (P : MvPolynomial ι (atPlace v))
    (l : n → ℝ) (h : Function.Bijective (label bs e)) (M : ℝ) : Prop :=
  ∀ (a C₀ : ℝ), 0 ≤ a → ∃ N : ℝ, 0 < N ∧
    ∀ S ≥ N, ∀ t : ℝ, |t| ≤ C₀*S → ∀ b : ℕ, 0 < b →
    ∀ {E : Type} [Field E] [Algebra ℚ E] [Algebra.IsAlgebraic ℚ E] (s : F →+* E),
      OneMap e v x g P s (weights (shifted ρ bs e l h a S t) (a*M) b) b

theorem map_at {l : n → ℝ} (h : Function.Bijective (label bs e))
    (hl : ∀ i, 0 < l i) (hb : ∀ c ∈ bs, ∀ i, 0 < c.l i)
    {d : ℝ} {g : Plan ι n v} {T : Matrix n n ℂ}
    (hv : Valid ρ T bs e μ c σ v x l d g)
    {P : MvPolynomial ι (atPlace v)} (hP : constantCoeff P = 0)
    (M : ℝ) (hM : 0 ≤ M) : MapAt ρ bs e v x g P l h M := by
  intro a C₀ ha
  obtain ⟨N,hN,hS⟩ := shifted_spacing ρ bs e l h a M C₀ hl hb
  refine ⟨N,hN,?_⟩
  intro S hS' t ht b hb' E _ _ _ s
  obtain ⟨hw,hd⟩ := hS S hS' t ht
  exact one_map e v x g P s ρ T bs μ c σ hv hP _ _ (mul_nonneg ha hM) _ hb' hw hd

end
end Erdos366.Affine
