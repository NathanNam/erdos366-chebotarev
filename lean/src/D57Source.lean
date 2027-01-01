import D57Mean
namespace Erdos366.Score
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
open Matrix Erdos366.Head Erdos366.Chain Erdos366.Edge Erdos366.Phase Erdos366.Change Erdos366.Noise
open scoped Matrix.Norms.L2Operator
variable {ι n R : Type} [Fintype n] [DecidableEq n] [CommRing R]

open Filter
variable [Fintype ι] (ρ : ι → ℝ) (bs : List (Link ι n))
  (e : n → ι) (μ : ℕ → n → ℂ) (c : ℝ)
variable {κ F : Type} [Field F] [NumberField F]
  (σ : F →+* ℂ) (v : NumberField.FinitePlace F) (x : κ → ℕ → n → F)
variable (key : ℕ → n → ι) (hk : ∀ j, Function.Injective (key j))
  (k : n → ι) (p : n → ℝ)

variable [Fintype κ] [Nonempty κ] [DecidableEq ι]
  [NumberField.IsTotallyComplex F] [IsGalois ℚ F]

/-- Spectral 5.7(i), 4067–4084 and 4493–4514, on the supplied factored
cascade. The same choices specialize at all degrees and work simultaneously
for all sufficiently large degrees, all large M and all compatible embeddings.
The map and simulation statement of part (ii) is separate. -/
theorem source_infty (l : n → ℝ) (ha : Aligned ρ (tail p) bs)
    (hl : Layout ρ e c (inlet (tail p) bs) l) (hi : Function.Injective k)
    (hp : ∀ i, 0 ≤ p i) {η : ℝ} (hη : 0 < η) :
    ∃ (g : Plan ι n v) (P : MvPolynomial ι (atPlace v)) (R₀ : ℝ),
      Valid ρ (tail p) bs e μ c σ v x l (η/6) g ∧
      MvPolynomial.constantCoeff P = 0 ∧ 0 < R₀ ∧ gate v g ≤ R₀ ∧
      (∀ {E : Type} [Field E] [Algebra ℚ E] (s : F →+* E) (i : κ)
        (w : ℕ → n → E) (u : n → E) (b : ℕ) (j : n → Fin (b^2)),
        atOne (entries e v x g s i w u P b j) =
          ∏ r, (MvPolynomial.X (e r) * original (tapped s (x i) w) u (bs.map Link.e) r) ^
            (j r).val) ∧
      ∀ᶠ b : ℕ in atTop, ∀ M ≥ R₀,
        ∀ {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] (pr : J → Nat.Primes)
          {E : Type} [Field E] [Algebra ℚ E] (s : F →+* E) (ζ : J → E),
        (∀ j, IsPrimitiveRoot (ζ j) (gridSize b (pr j) - 1)) →
        ∀ f : E →+* ℂ, f.comp s = σ →
          AtGrid ρ bs e μ c σ v x key hk k p g b pr s ζ P η f M := by
  let L := signals (fun i j => σ ∘ x i j) μ key hk bs
  have hd : 0 < η/3 := by positivity
  obtain ⟨P,R,h0,_,_,hlog,_⟩ := phase_cancel ρ L e k p hi hp v σ hd
  obtain ⟨g,h⟩ := select ρ (tail p) bs e μ c σ v x l ha hl (by positivity : 0 < η/6)
  let R₀ := max 1 (max R (gate v g))
  refine ⟨g,P,R₀,h,h0,lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    le_max_of_le_right (le_max_right _ _),?_,?_⟩
  · intro E _ _ s i w u b j
    exact specializes ρ (tail p) bs e μ c σ v x g s i w u h P b j
  filter_upwards [ceiling_mean ρ L e k p hi hp hη,
    Hermite.small_remainder (Fintype.card n) hd] with b hmean hr
  intro M hM J _ _ _ pr E _ _ s ζ hζ f hf
  obtain ⟨hR,hg⟩ := max_le_iff.mp ((max_le_iff.mp hM).2)
  apply grid_bound
  · intro t ht i a
    have ht' := hlog M hR t.2 ht.2 t.1 (torus_subset ρ ht.1)
    rw [show η/3/2 = η/6 by ring] at ht'
    exact bound_point ρ bs e μ c σ v x key hk k p g b pr s ζ P η f i a t
      h hr.1 hζ hf hg ht hr.2 ht'
  intro L' V t ht
  exact hmean t.1 ht.1 t.2 pr f ζ hζ
end
end Erdos366.Score
