import U211Common

namespace Erdos366.Prices.Torus
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Erdos366.Prices.Interp Erdos366.Prices.Laws
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem value_unique {A X ν : Type} [Field A] [Finite X]
    {v : AbsoluteValue A ℝ} {Q : PlanePrice v} {F H : Family ν A}
    (hF : IsGauss Q F) (hH : IsGauss Q H) (L : Layout Plane X)
    {P : X → MvPolynomial ν A} (hP : P ≠ 0) (w : ν → ℝ) :
    polyValue F L P w = polyValue H L P w :=
  tendsto_nhds_unique (hF.2.2.2.2.1 w L P hP) (hH.2.2.2.2.1 w L P hP)

local notation "Qbar" => AlgebraicClosure ℚ
variable {K ν X : Type} [Field K] [NumberField K] [Fintype X] [Finite ν]
variable {G : Functional circleWidth (trivAV Qbar)} {ρ : PairLaws Qbar}
variable {H : Family ν Qbar} {L : Layout Plane X} {t : ℝ}
variable {F : ∀ v : FinPlace ℚ, LocalPair Qbar v t → Family ν Qbar}

omit [Finite ν] in
/-- Polynomial values are determined by the Gauss limit for each input.
No joint choice of measurable extensions has to be supplied by the user. -/
theorem measurable_loss (ht : 0 < t) (hF : ∀ v q, IsGauss q.price (F v q))
    (H : Family ν Qbar) (L : Layout Plane X)
    {P : X → MvPolynomial ν Qbar} (hP : P ≠ 0) (w : ν → ℝ) (v : FinPlace ℚ) :
    Measurable (polyLoss H F L P w v) := by
  obtain ⟨D,hD,hm⟩ := measurable_local ν v t ht
  have he : polyLoss H F L P w v =
      fun q => polyValue H L P w - polyValue (D q) L P w := by
    funext q
    exact congrArg (polyValue H L P w - ·) (value_unique (hF v q) (hD q) L hP w)
  rw [he]
  exact measurable_const.sub (hm w L (insertPoly ∘ P))

end
end Erdos366.Prices.Torus
