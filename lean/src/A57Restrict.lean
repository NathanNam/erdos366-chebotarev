import A57Field

namespace Erdos366.Affine
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Matrix MvPolynomial Erdos366.Head Erdos366.Chain Erdos366.Edge Erdos366.Hermite Erdos366.Phase Erdos366.Score

open Erdos366.Prices.Interp OAI.NumberTheory.ExtendedRiemannHypothesis
variable {ι n E A : Type} [Field E] [Field A]

/-- Extend the coefficient embedding without changing the variables. -/
def liftRF (ι : Type) (u : E →+* A) : RF ι E →+* RF ι A :=
  IsFractionRing.lift (g := insertPoly.comp (MvPolynomial.map u))
    ((IsFractionRing.injective (MvPolynomial (Option ι) A) (RF ι A)).comp
      (MvPolynomial.map_injective u u.injective))

theorem lift_insert (u : E →+* A) (p : MvPolynomial (Option ι) E) :
    liftRF ι u (insertPoly p) = insertPoly (MvPolynomial.map u p) := by
  unfold liftRF insertPoly
  rw [IsFractionRing.lift_algebraMap]
  rfl

theorem subst_id :
    substVD (constants ι (RingHom.id E)) (phaseVar E) (gateVar ι E) = insertPoly := by
  rw [subst_field]
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply,map_C,RingHom.id_apply]
  intro j
  rw [RingHom.comp_apply,map_X]

variable {Q : PlanePrice (trivAV A)} {G : Family (Option ι) A}

def restrictAV (G : Family (Option ι) A) (u : E →+* A) (d : Option ι → ℝ) :
    AbsoluteValue (RF ι E) ℝ := (G.av d).comp (liftRF ι u).injective

theorem restrict_ultra (G : Family (Option ι) A) (u : E →+* A) (d : Option ι → ℝ) :
    IsNonarchimedean (restrictAV G u d) := by
  intro x y
  simp only [restrictAV,AbsoluteValue.comp_apply,map_add]
  exact gauss_ultra G d _ _

/-- On the smaller field this is the restriction of the actual Gauss
absolute value. All map entries below will already be defined over E. -/
theorem restrict_basis (hg : IsGauss Q G) (u : E →+* A) (e : n → ι) (l : n → ℝ)
    (w : ι → ℝ) (h : ℝ) (hh : 0 ≤ h) (b : ℕ) (hb : 0 < b)
    (hw : ∀ j, h ≤ w j) (hd : ∀ i k, l k < l i → h ≤ w (e i) - w (e k)) :
    Basis (integralRing _ (restrict_ultra G u (weights w h b)))
      (constants ι (RingHom.id E)) (phaseVar E) (gateVar ι E) e l := by
  have H := geometric_basis hg u e l w h hh b hb hw hd
  let R := integralRing _ (gauss_ultra G (weights w h b))
  have hV (j : ι) : liftRF ι u (phaseVar E j) = phaseVar A j := by
    rw [phaseVar,lift_insert,map_X]; rfl
  have hD : liftRF ι u (gateVar ι E) = gateVar ι A := by
    rw [gateVar,lift_insert,map_X]; rfl
  constructor
  · intro a
    change liftRF ι u (insertPoly (C a)) ∈ R
    rw [lift_insert,map_C]
    exact H.coeff a
  · intro j hj
    exact H.nz j ((hV j).symm.trans (by rw [hj,map_zero]))
  · intro j
    change liftRF ι u (phaseVar E j) ∈ R
    rw [hV]
    exact H.var j
  · intro j
    change liftRF ι u (gateVar ι E * phaseVar E j) ∈ R
    rw [map_mul,hV,hD]
    exact H.pair j
  · intro i k hik
    change liftRF ι u (phaseVar E (e i) / phaseVar E (e k)) ∈ R
    rw [map_div₀,hV,hV]
    exact H.ratio i k hik
  intro i k hik
  change liftRF ι u (gateVar ι E * (phaseVar E (e i) / phaseVar E (e k))) ∈ R
  rw [map_mul,map_div₀,hV,hV,hD]
  exact H.shift i k hik

end
end Erdos366.Affine
