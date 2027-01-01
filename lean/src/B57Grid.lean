import B57Fit
import B57Deform
import B57SignalsGrid
namespace Erdos366.Head
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Matrix Erdos366.Chain Erdos366.Edge Erdos366.Phase Erdos366.Change Erdos366.Noise
open scoped Matrix.Norms.L2Operator
variable {ι n R : Type} [Fintype n] [DecidableEq n] [CommRing R]

variable [Fintype ι] (ρ : ι → ℝ) (T : Matrix n n ℂ)
  (bs : List (Link ι n)) (e : n → ι) (μ : ℕ → n → ℂ) (c : ℝ)

variable {F : Type} [Field F] [NumberField F]
  (σ : F →+* ℂ) (v : NumberField.FinitePlace F)
  (ε α δ : ℝ) (τ : F ≃+* F) (ps : Program ι n (atPlace v))
  (B : Matrix n n (atPlace v)) (r : n → MvPolynomial ι (atPlace v))
  (Z : Matrix n n (MvPolynomial ι (atPlace v)))

/-- Full alphabet version. The same evaluated inputs define the continuous
score and the polynomial array. Only the targets enter the exact energy equality. -/
theorem on_grid {κ : Type} (x : κ → ℕ → n → F)
    (hfit : ∀ {E : Type} [Field E] (s : F →+* E) (k : κ) (w : ℕ → n → E) (u : n → E),
      Fit ρ T bs e μ c σ v ε α δ τ ps B r Z s (x k) w u)
    (key : ℕ → n → ι) (hk : ∀ j, Function.Injective (key j)) (tail : n → ι)
    {J : Type} [Fintype J] {b : ℕ} (hb : 2 ≤ b) (pr : J → Nat.Primes)
    {E : Type} [Field E] (s : F →+* E) (ζ : J → E)
    (hζ : ∀ j, IsPrimitiveRoot (ζ j) (gridSize b (pr j) - 1))
    (k : κ) (p : ι → Letter (gridSize b ∘ pr)) :
    let m := gridSize b ∘ pr
    let y₀ := fun k j => σ ∘ x k j
    let u := symbol m ζ ∘ (p ∘ tail)
    let w := fun j => symbol m ζ ∘ (p ∘ key j)
    let t := s.comp (atPlace v).subtype
    let a := tapped s (x k) w
    let q := poly t a (reflected s τ (x k) w) u ps
    let y := makeY t e B q r
    let A := makeZ t Z
    (∀ i, atOne (y i) = MvPolynomial.X (e i) * original a u (bs.map Link.e) i) ∧
    (∀ i j, atOne (A i j) = 0) ∧ A.IsSymm ∧
    ∀ f : E →+* ℂ, f.comp s = σ →
    ∀ M ≥ max (-Real.log α) (-Real.log δ), ∀ z ∈ disk ρ, ∀ D : ℂ, ‖D‖ ≤ Real.exp (-M) →
      let ev := MvPolynomial.eval₂ f (Option.elim' D z)
      let d := state ρ T bs e μ z (fun j => f ∘ a j) (f ∘ u)
      Near ρ T bs e μ c ε z (fun j => f ∘ a j) (f ∘ u) (ev ∘ y) (A.map ev) ∧
      Q d.X d.W = energy T tail (family ρ (signals y₀ μ key hk bs))
        (rotateRow ρ e) z k (alphabet m (f ∘ ζ) ∘ p) := by
  intro m y₀ u w t a q y A
  have h := hfit s k w u
  have hm : ∀ j, 4 ≤ m j := factor_lower_bound (m := m) hb
    (fun j => (grid_size_least b (pr j)).2.1)
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro f hf M hM z hz D hd ev d
  exact ⟨h.2.2.2 f hf (fun j i => symbol_norm m ζ f (p (key j i)) hm hζ)
    (fun i => symbol_norm m ζ f (p (tail i)) hm hζ) M hM z hz D hd,
    symbol_energy x μ key hk ρ bs T e tail z s f hf m ζ k p⟩
end
end Erdos366.Head
