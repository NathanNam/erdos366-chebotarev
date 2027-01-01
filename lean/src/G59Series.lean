import G59State
import G59Ray

namespace Erdos366.ConeBridge
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Beal.Gauss
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Empirical
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {I K X : Type} [Field K] {v : AbsoluteValue K ℝ} {Z : I → Type} {F : I → Finset Plane}

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open Erdos366.Prices.Torus Erdos366.Prices.Other Erdos366.Prices.Laws
open Erdos366.Prices.LocalCost Erdos366.Prices.Cut NumberField
local notation "Qbar" => AlgebraicClosure ℚ
variable {ν : Type} {t : ℝ} [Fintype I] [Fintype X] [∀ i, Fintype (Z i)]
variable {S : (∀ i, Z i) → X → MvPolynomial ν K}
variable {a : ℕ → Plane}

open MeasureTheory
open scoped RealInnerProductSpace
variable {H : Family ν Qbar} {J : Family (Option ν) Qbar}
variable {ρ : PairLaws Qbar} {ht : 0 < t}
variable {R : ∀ v : FinPlace ℚ, LocalPair Qbar v t → Family ν Qbar}
variable [∀ i, Nonempty (Z i)] [NumberField K]

def localPrice (i : K →+* Qbar)
    (R : ∀ v : FinPlace ℚ, LocalPair Qbar v t → Family ν Qbar)
    (L : Layout Plane X) (S : (∀ i, Z i) → X → MvPolynomial ν K)
    (w : ν → ℝ) (F : I → Finset Plane) : Rear.Losses t :=
  fun u q => conePrice i (R u q) L S w F

theorem cost_limit (i : K →+* Qbar) (H : Family ν Qbar) (J : Family (Option ν) Qbar)
    (L : Layout Plane X) (hs : Rear.separated S) (w : ν → ℝ) (t : ℝ)
    (hne : ∀ i, (F i).Nonempty) (hh : Enclosed F a)
    {p : InfinitePlace K → Presentation K Z X ν}
    (hp : ∀ v, Rear.separated (deformed (p v))) :
    Tendsto (fun n => mean (costs i H J (Rear.arrange (a n) L (∀ i, Z i) Z (scaled F n))
      (Rear.attach (Equiv.refl _) (scaled F n) S) w
      (fun v => Rear.bodyState (Equiv.refl _) (scaled F n) (p v)) t))
      atTop (𝓝 (mean fun v => stateCost i H J L S w F t (p v))) := by
  unfold LocalCost.mean
  refine tendsto_finsetSum Finset.univ fun v _ => ?_
  exact (amount_limit i H J L hs w t hne hh (hp v)).const_mul _

/-- The two convergence arguments for Along are consequences of the
square endpoint geometry and separation. Both use the same sequence. -/
theorem series (h : Rear.Along H J ρ ht R) (i : K →+* Qbar) (L : Layout Plane X)
    (w : ν → ℝ) (hs : Rear.separated S)
    (hint : ∀ d x j, IsIntegral ℤ ((S d x).coeff j))
    (C : I → ProperCone ℝ Plane) {e : Plane} (he : e ≠ 0)
    (hv : ∀ j, ∀ z ∈ C j, ‖z‖ = 1 → 0 ≤ ⟪z, e⟫)
    (p : InfinitePlace K → Presentation K Z X ν)
    (hS : ∀ v, atOne (p v).S = Function.uncurry S)
    (hp : ∀ v, Rear.separated (deformed (p v)))
    (hb : ∀ v, Rear.Bounds t v (p v)) :
    Rear.Conclusion i ρ ht
      (fun u q => conePrice i H L S w (boundary C) - localPrice i R L S w (boundary C) u q)
      (mean fun v => stateCost i H J L S w (boundary C) t (p v)) := by
  have hn : ∀ j, (boundary C j).Nonempty := fun j => Cone.squareEnds_nonempty he (hv j)
  have hh : Enclosed (boundary C) (ray e) := ray_hull he hv
  refine h i L w hs hint 0 (Equiv.refl _) p hS hb (ray e)
    (fun n => scaled (boundary C) n) (ray_escape he) _ _ ?_
    (cost_limit i H J L hs w t hn hh hp)
  intro u
  exact ae_of_all _ fun q => difference_limit i H (R u q) L hs hs w w hn hh

end
end Erdos366.ConeBridge
