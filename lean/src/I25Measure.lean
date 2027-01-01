import I25Converge
import I25Rational
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

namespace Erdos366.Prices.Interp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {A B ν X : Type} [Field A] [Field B] [Finite ν] [Finite X]
variable {a : Arena A B} {p : PriceAt B} {v : AbsoluteValue A ℝ}

variable {ι : Type*} [MeasurableSpace ι] {u : ι → AbsoluteValue A ℝ}
    (Q : ∀ i, PlanePrice (u i))
    (hm : ∀ {Y : Type} [Finite Y] (M : Layout Plane Y) (U : Y → A),
      Measurable (fun i => (Q i).real M U))

include hm in
omit [Finite ν] in
theorem measurable_approx (w : ν → ℝ) (L : Layout Plane X)
    (P : X → MvPolynomial ν A) (hP : P ≠ 0) (n : ℕ) :
    Measurable (fun i => approx (Q i) L P hP w n) := by
  let f (d : ν →₀ ℕ) (i : ι) :=
    (Q i).real (L.pow n) (coeff (tpow P n) d) - wt d w
  have h := Finset.measurable_sup' (active_nonempty (power_ne hP n)) (f := f)
    (fun d _ => (hm _ _).sub_const _)
  apply Measurable.div_const
  convert! h using 1
  ext i
  simp [peak, f]

include hm in
theorem measurable_polynomial (r : ∀ i, Lifted (Q i)) (w : ν → ℝ)
    (L : Layout Plane X) (P : X → MvPolynomial ν A) :
    Measurable (fun i => (extension (r i) w).real L (insertPoly ∘ P)) := by
  by_cases hp : P = 0
  · have hz : insertPoly ∘ P = (0 : X → RatFunField ν A) := by
      rw [hp]; exact funext fun _ => map_zero _
    simp only [hz, FlexPrice.real_zero]
    exact measurable_const
  exact measurable_of_tendsto_metrizable (fun n => measurable_approx Q hm w L P hp n)
    (tendsto_pi_nhds.mpr fun i => converges (r i) w L P hp)

end
end Erdos366.Prices.Interp
