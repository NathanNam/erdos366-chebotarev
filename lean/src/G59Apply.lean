import G59Series
import G59Budget
import G59Conditional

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

/-- The projection to the original tap coordinates recovers the same
code of the assignment in every deformation. -/
def CommonTaps (S : (∀ i, Z i) → X → MvPolynomial ν K)
    (p : InfinitePlace K → Presentation K Z X ν) : Prop :=
  ∃ (Y : Type) (tap : X → Y) (code : (∀ i, Z i) → Y), Function.Injective code ∧
    (∀ d x, S d x ≠ 0 → tap x = code d) ∧
    ∀ v d x, deformed (p v) d x ≠ 0 → tap x = code d

omit [Fintype I] [Fintype X] [∀ i, Fintype (Z i)] [∀ i, Nonempty (Z i)] [NumberField K] in
theorem supports (hn : ∀ d, S d ≠ 0) {p : InfinitePlace K → Presentation K Z X ν}
    (hS : ∀ v, atOne (p v).S = Function.uncurry S) (htap : CommonTaps S p) :
    Rear.separated S ∧ ∀ v, Rear.separated (deformed (p v)) := by
  obtain ⟨Y,tap,code,hi,h0,h1⟩ := htap
  refine ⟨⟨hn,fun d b x hd hb => hi ((h0 d x hd).symm.trans (h0 b x hb))⟩,
    fun v => ⟨?_,fun d b x hd hb => hi ((h1 v d x hd).symm.trans (h1 v b x hb))⟩⟩
  intro d hd
  apply hn d
  funext x
  have hx : (p v).S (d,x) = 0 := congrFun hd x
  have he := congrFun (hS v) (d,x)
  simpa [atOne,hx] using he.symm

/-- Spectral 5.9 for a family satisfying the recorded ordinary theorem.
The family itself is constructed in cone_realized. -/
theorem apply_along (hm : Marginals ρ) (h : Rear.Along H J ρ ht R)
    (i : K →+* Qbar) (L : Layout Plane X) (w : ν → ℝ)
    (hn : ∀ d, S d ≠ 0) (hint : ∀ d x j, IsIntegral ℤ ((S d x).coeff j))
    (C : I → ProperCone ℝ Plane) {e : Plane} (he : e ≠ 0)
    (hv : ∀ j, ∀ z ∈ C j, ‖z‖ = 1 → 0 ≤ ⟪z, e⟫)
    (p : InfinitePlace K → Presentation K Z X ν)
    (hS : ∀ v, atOne (p v).S = Function.uncurry S)
    (htap : CommonTaps S p) (hb : ∀ v, ExactBudget t v (p v)) :
    SelectedBound i ρ ht (conePrice i H L S w (boundary C))
      (localPrice i R L S w (boundary C))
      (LocalCost.mean fun v => stateCost i H J L S w (boundary C) t (p v)) := by
  obtain ⟨hs,hp⟩ := supports hn hS htap
  exact selected_bound hm (series h i L w hs hint C he hv p hS hp
    (fun v => bounds_of_exact (hb v)))

end
end Erdos366.ConeBridge
