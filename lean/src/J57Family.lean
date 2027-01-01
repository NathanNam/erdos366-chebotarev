import J57Symbol
import J57Uniform
import J57Poly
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

/-- A polynomial chosen over an extension specializes exactly and works
in every extension of the chosen complex embedding. -/
def Works (bs : List (Link ι n)) (σ : F →+* ℂ) (v : NumberField.FinitePlace F)
    (ε δ : ℝ) (c : F ≃+* F) (ps : Program ι n (atPlace v))
    {S : Type} [Field S] (s : F →+* S) (x : ℕ → n → F)
    (w : ℕ → n → S) (u : n → S) : Prop :=
  let a := tapped s x w
  let t := reflected s c x w
  let Y := poly (s.comp (atPlace v).subtype) a t u ps
  atOne ∘ Y = original a u (bs.map Link.e) ∧
  ∀ f : S →+* ℂ, f.comp s = σ → (∀ j i, ‖f (w j i)‖ = 1) → (∀ i, ‖f (u i)‖ = 1) →
    ∀ M ≥ -Real.log δ, ∀ z ∈ disk ρ, ∀ D : ℂ, ‖D‖ ≤ Real.exp (-M) →
    let W := (run (T *ᵥ (f ∘ u)) z (circuit ρ (fun j => f ∘ a j) bs)).W
    ∀ i, ‖MvPolynomial.eval₂ f (Option.elim' D z) (Y i) -
      ((inlet T bs)⁻¹ *ᵥ W) i‖ < ε

/-- Spectral 4403–4420. One common program before the extension,
the assignment, the noise, the embedding extension and the phase. -/
theorem finite_chain {bs : List (Link ι n)} (ha : Aligned ρ T bs)
    (σ : F →+* ℂ) (v : NumberField.FinitePlace F)
    (x : κ → ℕ → n → F) {ε : ℝ} (he : 0 < ε) :
    ∃ (c : F ≃+* F) (δ : ℝ) (ps : Program ι n (atPlace v)),
      (∀ y, σ (c y) = star (σ y)) ∧ 0 < δ ∧ δ ≤ 1 ∧
      Prepared ρ T (σ.comp (atPlace v).subtype) δ bs ps ∧
      ∀ {S : Type} [Field S] (s : F →+* S) (k : κ) (w : ℕ → n → S) (u : n → S),
        Works ρ T bs σ v ε δ c ps s (x k) w u := by
  obtain ⟨c,hc⟩ := conj_exists σ
  obtain ⟨H,hH,hx⟩ := signal_bound σ x bs.length
  obtain ⟨δ,ps,hδ,h1,hps,h⟩ := uniform_run ρ T _ (integral_dense v σ)
    ha (zero_le_one.trans hH) he
  refine ⟨c,δ,ps,hc,hδ,h1,hps,?_⟩
  intro S _ s k w u
  unfold Works
  intro a t Y
  constructor
  · rw [← prepared_edges ρ T hps]
    exact poly_one _ _ _ _ _
  intro f hf hw hu M hM z hz D hd W i
  have ht : (fun j => f ∘ t j) = star (fun j => f ∘ a j) :=
    (input_vectors hc s f hf (x k) w u hH (hx k) hw hu).1
  have hi := (input_vectors hc s f hf (x k) w u hH (hx k) hw hu).2
  have hev := poly_eval (s.comp (atPlace v).subtype) a t u ps f z D
  rw [← RingHom.comp_assoc,hf,ht] at hev
  change ‖(MvPolynomial.eval₂ f (Option.elim' D z) ∘ Y) i - _‖ < ε
  rw [show MvPolynomial.eval₂ f (Option.elim' D z) ∘ Y = _ from hev]
  exact h z hz D (disk_small hδ hM hd) _ _ hi i
end
end Erdos366.Chain
