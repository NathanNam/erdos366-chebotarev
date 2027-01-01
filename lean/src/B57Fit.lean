import B57Limit
import B57Poly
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
  {E : Type} [Field E] (s : F →+* E) (x : ℕ → n → F)
  (w : ℕ → n → E) (u : n → E)

/-- One pair with its actual specialization and uniform approximation. -/
def Fit : Prop :=
  let t := s.comp (atPlace v).subtype
  let a := tapped s x w
  let q := poly t a (reflected s τ x w) u ps
  let y := makeY t e B q r
  let A := makeZ t Z
  (∀ i, atOne (y i) = MvPolynomial.X (e i) * original a u (bs.map Link.e) i) ∧
    (∀ i j, atOne (A i j) = 0) ∧ A.IsSymm ∧
    ∀ f : E →+* ℂ, f.comp s = σ → (∀ j i, ‖f (w j i)‖ = 1) → (∀ i, ‖f (u i)‖ = 1) →
    ∀ M ≥ max (-Real.log α) (-Real.log δ), ∀ z ∈ disk ρ, ∀ D : ℂ, ‖D‖ ≤ Real.exp (-M) →
      let ev := MvPolynomial.eval₂ f (Option.elim' D z)
      Near ρ T bs e μ c ε z (fun j => f ∘ a j) (f ∘ u) (ev ∘ y) (A.map ev)

theorem assemble {H₀ : ℝ} (ha : Aligned ρ T bs) (hh : 1 ≤ H₀)
    (hx : ∀ j < bs.length, ∀ i, ‖σ (x j i)‖ + 1 ≤ H₀)
    (hc : ∀ y, σ (τ y) = star (σ y)) (hα : 0 < α)
    (hstable : Stable ρ T bs e μ c H₀ ε α)
    (hB : ∀ i j, ‖σ ((atPlace v).subtype (B i j)) -
      normalized ρ e c (inlet T bs) i j‖ < α)
    (hR : Covers ρ T bs e μ c (σ.comp (atPlace v).subtype) α r Z)
    (h : Works ρ T bs σ v α δ τ ps s x w u) :
    Fit ρ T bs e μ c σ v ε α δ τ ps B r Z s x w u := by
  unfold Fit
  intro t a q y A
  refine ⟨?_,makeZ_one t Z,makeZ_symm t Z hR.2.2.1,?_⟩
  · intro i
    rw [show y = makeY t e B q r from rfl, makeY_one]
    exact congrArg (MvPolynomial.X (e i) * ·) (congrFun h.1 i)
  intro f hf hw hu M hM z hz D hd ev
  have hi := (input_vectors hc s f hf x w u hh hx hw hu).2
  have ht : f.comp t = σ.comp (atPlace v).subtype := by
    rw [show t = s.comp (atPlace v).subtype from rfl, ← RingHom.comp_assoc,hf]
  have hy : ev ∘ y = _ := makeY_eval t e B q r f z D
  have hz' : A.map ev = _ := makeZ_eval t Z f z D
  rw [ht] at hy hz'
  rw [hy,hz']
  have hd' := disk_small hα (max_le_iff.mp hM).1 hd
  apply hstable z hz _ _ hi D hd' _ _ _ _ (fun i j => (hB i j).le)
  · intro i
    rw [exact_chain ρ T ha hz]
    exact (h.2 f hf hw hu M (max_le_iff.mp hM).2 z hz D hd i).le
  · exact fun i => ((hR.2.2.2 z hz).1 i).le
  exact fun i j => ((hR.2.2.2 z hz).2 i j).le
end
end Erdos366.Head
