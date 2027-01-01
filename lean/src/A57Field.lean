import A57Input
import A57Ball
import A57Gauss

namespace Erdos366.Affine
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Matrix MvPolynomial Erdos366.Head Erdos366.Chain Erdos366.Edge Erdos366.Hermite Erdos366.Phase Erdos366.Score

open Erdos366.Prices.Interp OAI.NumberTheory.ExtendedRiemannHypothesis
variable {ι n E A : Type} [Field E] [Field A]
abbrev RF (ι A : Type) [Field A] := RatFunField (Option ι) A

def constants (ι : Type) (u : E →+* A) : E →+* RF ι A :=
  (insertPoly.comp C).comp u

def phaseVar (A : Type) [Field A] (j : ι) : RF ι A := insertPoly (X (some j))

def gateVar (ι A : Type) [Field A] : RF ι A := insertPoly (X none)

/-- This substitution is the actual polynomial inclusion into the
fraction field after extending coefficients. -/
theorem subst_field (u : E →+* A) :
    substVD (constants ι u) (phaseVar A) (gateVar ι A) =
      insertPoly.comp (MvPolynomial.map u) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [substVD,eval₂Hom_C,RingHom.comp_apply,map_C]
    rfl
  intro j
  rw [substVD,eval₂Hom_X',RingHom.comp_apply,map_X]
  cases j <;> rfl

variable {Q : PlanePrice (trivAV A)} {G : Family (Option ι) A}

theorem geometric_basis (hg : IsGauss Q G) (u : E →+* A) (e : n → ι) (l : n → ℝ)
    (w : ι → ℝ) (h : ℝ) (hh : 0 ≤ h) (b : ℕ) (hb : 0 < b)
    (hw : ∀ j, h ≤ w j) (hd : ∀ i k, l k < l i → h ≤ w (e i) - w (e k)) :
    Basis (integralRing (G.av (weights w h b)) (gauss_ultra G _))
      (constants ι u) (phaseVar A) (gateVar ι A) e l := by
  apply basis_of_values _ _ _ _ _ _ _ hh hb (fun a => gauss_C hg _ (u a)) _ _ hw hd
  · intro j
    exact gauss_X hg _ (some j)
  · rw [gateVar,gauss_X hg]
    change Real.exp (-(-h / b)) = _
    rw [neg_div,neg_neg]

end
end Erdos366.Affine
