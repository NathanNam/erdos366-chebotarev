import OAI.NumberTheory.Beal.Gauss.Lift
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Restrict
import Mathlib.RingTheory.Localization.FractionRing

namespace Erdos366.Prices.Interp
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A B ν : Type} [Field A] [Field B] [Finite ν] {a : Arena A B} {p : PriceAt B}

/-- The polynomial substitution is injective at a good price, so every
nonzero denominator remains nonzero in the ambient field. -/
def fracMap (hg : Good a p) (w : ν → ℝ) : FractionRing (MvPolynomial ν A) →+* B :=
  IsFractionRing.lift (hg.inj w)

theorem fracMap_poly (hg : Good a p) (w : ν → ℝ) (T : MvPolynomial ν A) :
    fracMap hg w (algebraMap (MvPolynomial ν A) (FractionRing (MvPolynomial ν A)) T) =
      a.eval w T :=
  IsFractionRing.lift_algebraMap (hg.inj w) T

def fracAV (hg : Good a p) (w : ν → ℝ) :
    AbsoluteValue (FractionRing (MvPolynomial ν A)) ℝ :=
  p.av.comp (fracMap hg w).injective

theorem frac_av (hg : Good a p) (w : ν → ℝ) (T : MvPolynomial ν A) :
    fracAV hg w (algebraMap (MvPolynomial ν A) (FractionRing (MvPolynomial ν A)) T) =
      p.av (a.eval w T) :=
  congrArg p.av (fracMap_poly hg w T)

/-- Restrict the full price, including all tensor and local-map axioms. -/
def fracPrice (hg : Good a p) (w : ν → ℝ) : PlanePrice (fracAV hg w) :=
  p.price.restrict (fracMap hg w) (fun _ => rfl)

theorem frac_real (hg : Good a p) (w : ν → ℝ) {X : Type} [Finite X]
    (L : Layout Plane X) (T : X → MvPolynomial ν A) :
    (fracPrice hg w).real L ((algebraMap (MvPolynomial ν A) (FractionRing (MvPolynomial ν A))) ∘ T) =
      p.price.real L (a.eval w ∘ T) := by
  change p.price.real L (fun x => fracMap hg w (algebraMap (MvPolynomial ν A) _ (T x))) = _
  exact congrArg (p.price.real L) (funext fun x => fracMap_poly hg w (T x))

end
end Erdos366.Prices.Interp
