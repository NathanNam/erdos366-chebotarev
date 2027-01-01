import A57Bound
import A57Price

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
variable (key : ℕ → n → ι) (hk : ∀ j, Function.Injective (key j))
  (k : n → ι) (p : n → ℝ)

variable [Fintype κ] [Nonempty κ] [DecidableEq ι]
  [NumberField.IsTotallyComplex F] [IsGalois ℚ F]

/-- Spectral 4067–4095 for the supplied factored data. The same
polynomials give specialization, the geometric map at every admissible
spacing and the bound at infinity. The last sentence on the simulation
hypotheses of Lemma 5.6 is outside this statement. -/
theorem source_affine (l : n → ℝ) (ha : Aligned ρ (tail p) bs)
    (hl : Layout ρ e c (inlet (tail p) bs) l) (hi : Function.Injective k)
    (hp : ∀ i, 0 ≤ p i)
    (hb : Function.Bijective (label bs e)) (h₀ : ∀ i, 0 < l i)
    (h₁ : ∀ a ∈ bs, ∀ i, 0 < a.l i) {η : ℝ} (hη : 0 < η) :
    ∃ (g : Plan ι n v) (P : MvPolynomial ι (atPlace v)) (R₀ : ℝ),
      Valid ρ (tail p) bs e μ c σ v x l (η/6) g ∧
      MvPolynomial.constantCoeff P = 0 ∧ 0 < R₀ ∧ gate v g ≤ R₀ ∧
      (∀ {E : Type} [Field E] [Algebra ℚ E] (s : F →+* E) (i : κ)
        (w : ℕ → n → E) (u : n → E) (b : ℕ) (j : n → Fin (b^2)),
        Chain.atOne (entries e v x g s i w u P b j) =
          ∏ r, (MvPolynomial.X (e r) * original (tapped s (x i) w) u (bs.map Link.e) r) ^
            (j r).val) ∧
      (∀ M ≥ R₀, MapAt ρ bs e v x g P l hb M) ∧
      ∀ᶠ b : ℕ in atTop, ∀ M ≥ R₀,
        ∀ {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] (pr : J → Nat.Primes)
          {E : Type} [Field E] [Algebra ℚ E] (s : F →+* E) (ζ : J → E),
        (∀ j, IsPrimitiveRoot (ζ j) (gridSize b (pr j) - 1)) →
        ∀ f : E →+* ℂ, f.comp s = σ →
          AtGrid ρ bs e μ c σ v x key hk k p g b pr s ζ P η f M := by
  obtain ⟨g,P,R,h,hP,hR,hg,hs,ha'⟩ :=
    source_infty ρ bs e μ c σ v x key hk k p l ha hl hi hp hη
  exact ⟨g,P,R,h,hP,hR,hg,hs,
    fun M hM => map_at ρ bs e μ c σ v x hb h₀ h₁ h hP M (hR.le.trans hM),ha'⟩

end
end Erdos366.Affine
