import A57Geometric
import A57Map

namespace Erdos366.Affine
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Matrix MvPolynomial Erdos366.Head Erdos366.Chain Erdos366.Edge Erdos366.Hermite Erdos366.Phase Erdos366.Score

open Erdos366.Change Erdos366.Noise Erdos366.Prices.Interp
variable {ι n : Type} [Fintype n] [DecidableEq n]
variable {κ F : Type} [Field F] [NumberField F]
  (e : n → ι) (v : NumberField.FinitePlace F) (x : κ → ℕ → n → F)
  (g : Plan ι n v) (P : MvPolynomial ι (atPlace v))
variable {E : Type} [Field E] (s : F →+* E)

/-- The perturbed sensor before simulation. No change is made to the signal
or either set of noise letters when the array is formed. -/
def sensor (i : κ) (w : ℕ → n → E) (u : n → E) (j : n) : RF ι E :=
  phaseVar E (e j) * insertPoly (poly (s.comp (atPlace v).subtype)
    (tapped s (x i) w) (reflected s g.τ (x i) w) u g.ps j)

variable [Algebra ℚ E] [Algebra.IsAlgebraic ℚ E]

/-- Geometric integrality and the simultaneous matrix identity. Its columns
include the zero power and the upper endpoint in each coordinate. -/
def OneMap (d : Option ι → ℝ) (b : ℕ) : Prop :=
  ∃ T : Matrix (n → Fin (b^2)) (n → Fin (Fintype.card n * (b^2-1)+1)) (RF ι E),
    (∀ j k, geometric E d (T j k) ≤ 1) ∧
    ∀ (i : κ) (w : ℕ → n → E) (u : n → E),
      T *ᵥ (fun k => ∏ j, sensor e v x g s i w u j ^ (k j).val) =
        insertPoly ∘ entries e v x g s i w u P b

variable [Fintype ι] (ρ : ι → ℝ) (T₀ : Matrix n n ℂ) (bs : List (Link ι n))
  (μ : ℕ → n → ℂ) (c : ℝ) (σ : F →+* ℂ)

/-- The score package supplies all the coefficient conditions. No
integrality or nonvanishing hypothesis on an assignment is used here. -/
theorem one_map {l : n → ℝ} {δ : ℝ} (hv : Valid ρ T₀ bs e μ c σ v x l δ g)
    (hP : constantCoeff P = 0) (W : ι → ℝ) (h : ℝ) (hh : 0 ≤ h)
    (b : ℕ) (hb : 0 < b) (hw : ∀ j, h ≤ W j)
    (hd : ∀ i k, l k < l i → h ≤ W (e i) - W (e k)) :
    OneMap e v x g P s (weights W h b) b := by
  have H := field_basis E e l W h hh b hb hw hd
  obtain ⟨T,hT,hq⟩ := deformed_map (s.comp (atPlace v).subtype)
    (constants ι (RingHom.id E)) (phaseVar E) (gateVar ι E)
    e g.B g.r g.Z P H hv.ho hv.hr.1 hv.hr.2.1 hP b
  refine ⟨T,hT,fun i w u => ?_⟩
  have hi := hq (poly (s.comp (atPlace v).subtype) (tapped s (x i) w)
    (reflected s g.τ (x i) w) u g.ps)
  simp only [inputs,subst_id] at hi
  exact hi

end
end Erdos366.Affine
