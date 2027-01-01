import I25Frac
import OAI.NumberTheory.Beal.Gauss.Power
import Mathlib.RingTheory.Localization.Integer
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

namespace Erdos366.Prices.Interp
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped nonZeroDivisors
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A ν : Type} [Field A]
local notation "R" => MvPolynomial ν A
local notation "K" => FractionRing (MvPolynomial ν A)

/-- Clear every denominator in a fixed finite tensor using one polynomial,
independent of the parameter. The cost of the denominator is itself the
value of a polynomial tensor with a single entry. -/
theorem measurable_fractions {ι : Type*} [MeasurableSpace ι] {u : ι → AbsoluteValue K ℝ}
    (Q : ∀ i, PlanePrice (u i))
    (h : ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → R),
      Measurable (fun i => (Q i).real L ((algebraMap R K) ∘ T)))
    {X : Type} [Finite X] (L : Layout Plane X) (T : X → K) :
    Measurable (fun i => (Q i).real L T) := by
  by_cases hT : T = 0
  · simp only [hT, FlexPrice.real_zero]
    exact measurable_const
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite R⁰ T
  let c := algebraMap R K (d : R)
  have hc : c ≠ 0 := (IsLocalization.map_units K d).ne_zero
  have he (x : X) : ∃ y : R, algebraMap R K y = c * T x := by
    rw [← Algebra.smul_def]
    exact hd x
  choose P hP using he
  have ht : (algebraMap R K) ∘ P = c • T := funext hP
  let U := Layout.subsingle Plane Unit
  have hv (i : ι) : (Q i).real U (fun _ => c) = Real.log (u i c) := by
    have hn : (fun _ : Unit => c) ≠ 0 := fun h => hc (congrFun h ())
    apply WithBot.coe_injective
    rw [← (Q i).val_eq_real U hn, (Q i).val_const, logBot, ite_eq_right ((u i).pos hc).ne']
  have eq : (fun i => (Q i).real L T) =
      (fun i => (Q i).real L ((algebraMap R K) ∘ P)) -
      (fun i => (Q i).real U ((algebraMap R K) ∘ fun _ => (d : R))) := by
    funext i
    rw [Pi.sub_apply, ht, real_smul _ _ hc hT]
    change _ = _ - (Q i).real U (fun _ => c)
    rw [hv, add_sub_cancel_left]
  rw [eq]
  exact (h L P).sub (h U (fun _ => (d : R)))

end
end Erdos366.Prices.Interp
