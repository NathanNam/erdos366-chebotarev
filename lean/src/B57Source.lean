import B57Grid
namespace Erdos366.Head
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Matrix Erdos366.Chain Erdos366.Edge Erdos366.Phase Erdos366.Change Erdos366.Noise
open scoped Matrix.Norms.L2Operator
variable {ι n R : Type} [Fintype n] [DecidableEq n] [CommRing R]

variable [Fintype ι] (ρ : ι → ℝ) (T : Matrix n n ℂ)
  (bs : List (Link ι n)) (e : n → ι) (μ : ℕ → n → ℂ) (c : ℝ)

variable {κ F : Type} [Fintype κ] [Field F] [NumberField F]
  [NumberField.IsTotallyComplex F] [IsGalois ℚ F]

/-- Spectral 4450–4474. The same coefficients and the same prepared list
are chosen for every assignment, extension and unit noise. Apply on_grid
at the prescribed product alphabets and head_one for every Hermite index. -/
theorem source_head (l : n → ℝ) (ha : Aligned ρ T bs)
    (hl : Layout ρ e c (inlet T bs) l)
    (σ : F →+* ℂ) (v : NumberField.FinitePlace F) (x : κ → ℕ → n → F)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (τ : F ≃+* F) (α δ : ℝ) (ps : Program ι n (atPlace v))
      (B : Matrix n n (atPlace v)) (r : n → MvPolynomial ι (atPlace v))
      (Z : Matrix n n (MvPolynomial ι (atPlace v))),
      (∀ y, σ (τ y) = star (σ y)) ∧ 0 < α ∧ α ≤ 1 ∧ 0 < δ ∧ δ ≤ 1 ∧
      Prepared ρ T (σ.comp (atPlace v).subtype) δ bs ps ∧
      ordered l B ∧ (∀ i j, ‖σ ((atPlace v).subtype (B i j)) -
        normalized ρ e c (inlet T bs) i j‖ < α) ∧
      Covers ρ T bs e μ c (σ.comp (atPlace v).subtype) α r Z ∧
      ∀ {E : Type} [Field E] (s : F →+* E) (k : κ) (w : ℕ → n → E) (u : n → E),
        Fit ρ T bs e μ c σ v ε α δ τ ps B r Z s (x k) w u := by
  obtain ⟨H₀,hH,hx⟩ := signal_bound σ x bs.length
  obtain ⟨α,hα,h1,hstable⟩ := stable ρ T bs e μ c ha (zero_le_one.trans hH) he
  obtain ⟨τ,δ,ps,hc,hδ,hδ1,hps,h⟩ := finite_chain ρ T ha σ v x hα
  have ho := row_order ρ e c (inlet T bs) l hl
  obtain ⟨B,hord,hB⟩ := choose_rows l _ (integral_dense v σ) ho hα
  obtain ⟨r,Z,hR⟩ := cover ρ T bs e μ c _ (integral_dense v σ) hα
  refine ⟨τ,α,δ,ps,B,r,Z,hc,hα,h1,hδ,hδ1,hps,hord,hB,hR,?_⟩
  intro E _ s k w u
  exact assemble ρ T bs e μ c σ v ε α δ τ ps B r Z s (x k) w u ha hH (hx k)
    hc hα hstable hB hR (h s k w u)
end
end Erdos366.Head
