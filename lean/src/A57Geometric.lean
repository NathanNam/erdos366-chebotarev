import A57Restrict

namespace Erdos366.Affine
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Matrix MvPolynomial Erdos366.Head Erdos366.Chain Erdos366.Edge Erdos366.Hermite Erdos366.Phase Erdos366.Score

open Erdos366.Prices.Interp OAI.NumberTheory.ExtendedRiemannHypothesis
variable {ι n E A : Type} [Field E] [Field A]
variable {Q : PlanePrice (trivAV A)} {G : Family (Option ι) A}

theorem restrict_polynomial (hg : IsGauss Q G) (u : E →+* A)
    (d : Option ι → ℝ) (P : MvPolynomial (Option ι) E) :
    restrictAV G u d (insertPoly P) = gauss (trivAV E) d P := by
  classical
  rw [restrictAV,AbsoluteValue.comp_apply,lift_insert,hg.1]
  by_cases hp : P = 0
  · simp [hp,gauss]
  have hq := (map_ne_zero_iff _ (MvPolynomial.map_injective u u.injective)).mpr hp
  rw [gauss,dite_eq_right hq,gauss,dite_eq_right hp]
  apply Finset.sup'_congr
  · exact support_map_of_injective P u.injective
  intro m hm
  have hv := mem_support_iff.mp hm
  rw [trivAV_eq_one hv]
  have hw := mem_support_iff.mp (show m ∈ P.support by
    rwa [support_map_of_injective P u.injective] at hm)
  rw [trivAV_eq_one hw]

def familyAV (ι : Type) := (gauss_exists (Option ι)).choose

variable [Algebra ℚ E] [Algebra.IsAlgebraic ℚ E]

/-- On the rational function field over the chosen algebraic extension E. -/
def geometric (E : Type) [Field E] [Algebra ℚ E] [Algebra.IsAlgebraic ℚ E]
    (d : Option ι → ℝ) : AbsoluteValue (RF ι E) ℝ :=
  restrictAV (familyAV ι) (IsAlgClosed.lift (R := ℚ) (S := E)).toRingHom d

theorem geometric_polynomial (d : Option ι → ℝ) (P : MvPolynomial (Option ι) E) :
    geometric E d (insertPoly P) = gauss (trivAV E) d P :=
  restrict_polynomial (gauss_exists (Option ι)).choose_spec.choose_spec
    (IsAlgClosed.lift (R := ℚ) (S := E)).toRingHom d P

theorem geometric_fraction (d : Option ι → ℝ) (P T : MvPolynomial (Option ι) E) :
    geometric E d (insertPoly P / insertPoly T) =
      gauss (trivAV E) d P / gauss (trivAV E) d T := by
  rw [map_div₀,geometric_polynomial,geometric_polynomial]

theorem geometric_ultra (E : Type) [Field E] [Algebra ℚ E] [Algebra.IsAlgebraic ℚ E]
    (d : Option ι → ℝ) : IsNonarchimedean (geometric E d) :=
  restrict_ultra _ _ _

theorem field_basis (E : Type) [Field E] [Algebra ℚ E] [Algebra.IsAlgebraic ℚ E]
    (e : n → ι) (l : n → ℝ) (w : ι → ℝ) (h : ℝ) (hh : 0 ≤ h) (b : ℕ) (hb : 0 < b)
    (hw : ∀ j, h ≤ w j) (hd : ∀ i k, l k < l i → h ≤ w (e i) - w (e k)) :
    Basis (integralRing _ (geometric_ultra E (weights w h b)))
      (constants ι (RingHom.id E)) (phaseVar E) (gateVar ι E) e l :=
  restrict_basis (gauss_exists (Option ι)).choose_spec.choose_spec
    (IsAlgClosed.lift (R := ℚ) (S := E)).toRingHom e l w h hh b hb hw hd

end
end Erdos366.Affine
