import J57Family
import J57Group
namespace Erdos366.Chain
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Matrix Erdos366.Edge Erdos366.Phase Erdos366.Change Erdos366.Noise
open scoped Matrix.Norms.L2Operator
variable {ι n R : Type} [Fintype n] [DecidableEq n] [CommRing R]

open scoped MatrixOrder ComplexOrder
variable [Fintype ι] (ρ : ι → ℝ) (T : Matrix n n ℂ)

variable {κ F : Type} [Fintype κ] [Field F] [NumberField F]
  [NumberField.IsTotallyComplex F] [IsGalois ℚ F]

/-- Spectral 4353–4420, for every finite list and every product of
the prescribed noise alphabets. The same program has the monomial scores
of 4422–4437 at all sufficiently large spacings for each fixed shift. -/
theorem source_chain {bs : List (Link ι n)} (ha : Aligned ρ T bs)
    (hl : ∀ b ∈ bs, ∀ i, 0 < b.l i)
    (σ : F →+* ℂ) (v : NumberField.FinitePlace F)
    (x : κ → ℕ → n → F) {ε : ℝ} (he : 0 < ε) :
    ∃ (c : F ≃+* F) (δ : ℝ) (ps : Program ι n (atPlace v)),
      (∀ y, σ (c y) = star (σ y)) ∧ 0 < δ ∧ δ ≤ 1 ∧
      Prepared ρ T (σ.comp (atPlace v).subtype) δ bs ps ∧
      (∀ (shift : ι → ℝ) (d : ℝ), 0 ≤ d → ∃ N : ℝ, 0 < N ∧
        ∀ S ≥ N, ∀ w : ι → ℝ, (∀ j, 0 ≤ w j) →
        (∀ b ∈ bs, ∀ i, w (b.e i) = S * b.l i + shift (b.e i)) →
        Scored S d w bs ps) ∧
      ∀ {J : Type} [Fintype J] (b : ℕ), 2 ≤ b → ∀ pr : J → Nat.Primes,
      let m := gridSize b ∘ pr
      ∀ {E : Type} [Field E] (s : F →+* E) (ζ : J → E),
      (∀ j, IsPrimitiveRoot (ζ j) (m j - 1)) →
      ∀ (k : κ) (p : ℕ → n → Letter m) (q : n → Letter m),
        let u := symbol m ζ ∘ q
        let w := fun j => symbol m ζ ∘ p j
        let a := tapped s (x k) w
        let t := reflected s c (x k) w
        let Y := poly (s.comp (atPlace v).subtype) a t u ps
        atOne ∘ Y = original a u (bs.map Link.e) ∧
        ∀ f : E →+* ℂ, f.comp s = σ →
        ∀ M ≥ -Real.log δ, ∀ z ∈ disk ρ, ∀ D : ℂ, ‖D‖ ≤ Real.exp (-M) →
          let W := (run (T *ᵥ (f ∘ u)) z (circuit ρ (fun j => f ∘ a j) bs)).W
          ∀ i, ‖MvPolynomial.eval₂ f (Option.elim' D z) (Y i) -
            ((inlet T bs)⁻¹ *ᵥ W) i‖ < ε := by
  obtain ⟨c,δ,ps,hc,hδ,h1,hps,h⟩ := finite_chain ρ T ha σ v x he
  refine ⟨c,δ,ps,hc,hδ,h1,hps,?_,?_⟩
  · intro shift d hd
    obtain ⟨N,hN,hn⟩ := prepared_scores (R := atPlace v) ρ T bs hl shift d hd
    exact ⟨N,hN,fun S hS w hw he' => hn S hS w hw he' _ _ _ hps⟩
  intro J _ b hb pr m E _ s ζ hζ k p q u w a t Y
  have hm : ∀ j, 4 ≤ m j := factor_lower_bound (m := m) hb
    (fun j => (grid_size_least b (pr j)).2.1)
  have hy := h s k w u
  refine ⟨hy.1,?_⟩
  intro f hf
  exact hy.2 f hf (fun j i => symbol_norm m ζ f (p j i) hm hζ)
    (fun i => symbol_norm m ζ f (q i) hm hζ)
end
end Erdos366.Chain
