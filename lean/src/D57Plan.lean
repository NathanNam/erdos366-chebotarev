import D57Transfer
namespace Erdos366.Score
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Matrix Erdos366.Head Erdos366.Chain Erdos366.Edge Erdos366.Phase Erdos366.Change Erdos366.Noise
open scoped Matrix.Norms.L2Operator
variable {ι n R : Type} [Fintype n] [DecidableEq n] [CommRing R]

variable [Fintype ι] (ρ : ι → ℝ) (T : Matrix n n ℂ)
  (bs : List (Link ι n)) (e : n → ι) (μ : ℕ → n → ℂ) (c : ℝ)

variable {κ F : Type} [Field F] [NumberField F]
  (σ : F →+* ℂ) (v : NumberField.FinitePlace F) (x : κ → ℕ → n → F)

/-- All choices precede the extension, alphabet, assignment and phase. -/
structure Plan (ι n : Type) {F : Type} [Field F] [NumberField F]
    (v : NumberField.FinitePlace F) where
  τ : F ≃+* F
  H₀ : ℝ
  ε : ℝ
  α : ℝ
  δ : ℝ
  ps : Program ι n (atPlace v)
  B : Matrix n n (atPlace v)
  r : n → MvPolynomial ι (atPlace v)
  Z : Matrix n n (MvPolynomial ι (atPlace v))

def gate (g : Plan ι n v) : ℝ := max (-Real.log g.α) (-Real.log g.δ)

structure Valid (l : n → ℝ) (d : ℝ) (g : Plan ι n v) : Prop where
  hh : 1 ≤ g.H₀
  hx : ∀ k, ∀ j < bs.length, ∀ i, ‖σ (x k j i)‖ + 1 ≤ g.H₀
  he : 0 < g.ε
  ht : Transfers ρ T bs e μ c g.H₀ d g.ε
  hc : ∀ y, σ (g.τ y) = star (σ y)
  hα : 0 < g.α ∧ g.α ≤ 1
  hδ : 0 < g.δ ∧ g.δ ≤ 1
  hp : Prepared ρ T (σ.comp (atPlace v).subtype) g.δ bs g.ps
  ho : ordered l g.B
  hb : ∀ i j, ‖σ ((atPlace v).subtype (g.B i j)) - normalized ρ e c (inlet T bs) i j‖ < g.α
  hr : Covers ρ T bs e μ c (σ.comp (atPlace v).subtype) g.α g.r g.Z
  hf : ∀ {E : Type} [Field E] (s : F →+* E) (k : κ) (w : ℕ → n → E) (u : n → E),
    Fit ρ T bs e μ c σ v g.ε g.α g.δ g.τ g.ps g.B g.r g.Z s (x k) w u

variable [Fintype κ] [NumberField.IsTotallyComplex F] [IsGalois ℚ F]

theorem select (l : n → ℝ) (ha : Aligned ρ T bs)
    (hl : Layout ρ e c (inlet T bs) l) {d : ℝ} (hd : 0 < d) :
    ∃ g, Valid ρ T bs e μ c σ v x l d g := by
  obtain ⟨H₀,hH,hx⟩ := signal_bound σ x bs.length
  obtain ⟨ε,he,ht⟩ := transfer ρ T bs e μ c ha (zero_le_one.trans hH) hd
  obtain ⟨τ,α,δ,ps,B,r,Z,hc,hα,h1,hδ,h2,hp,ho,hb,hr,hf⟩ :=
    source_head ρ T bs e μ c l ha hl σ v x he
  exact ⟨⟨τ,H₀,ε,α,δ,ps,B,r,Z⟩,hH,hx,he,ht,hc,⟨hα,h1⟩,⟨hδ,h2⟩,hp,ho,hb,hr,hf⟩
end
end Erdos366.Score
