import R59Select
import R59Increment

namespace Erdos366.Rear
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Beal.Cone
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Empirical
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {I D K : Type} [Field K] {v : AbsoluteValue K ℝ}
variable {Z : I → Type} {B : I → Finset Plane} {k : ℕ} {h : D → Fin (k+1)}
variable {X Y : Type}
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Gauss
open Erdos366.Prices.Torus Erdos366.Prices.Other Erdos366.Prices.Laws
open Erdos366.Prices.LocalCost NumberField
local notation "Qbar" => AlgebraicClosure ℚ

variable {ν : Type} {S : D → X → MvPolynomial ν K} {i : K →+* Qbar}
variable {L : Layout Plane X} {H : Family ν Qbar} {w : ν → ℝ}
variable {e t r C : ℝ}

def lifted (i : K →+* Qbar) (S : D → X → MvPolynomial ν K) :
    D → X → RatFunField ν Qbar := fun d => liftPoly i (S d)

theorem separated_lift (i : K →+* Qbar) (hs : separated S) : separated (lifted i S) := by
  refine ⟨fun d => mt (lifted_zero i _).mp (hs.1 d),?_⟩
  intro d e x hd he
  apply hs.2 d e x
  · intro h
    simp [lifted,liftPoly,h] at hd
  intro h
  simp [lifted,liftPoly,h] at he

theorem lifted_attach (i : K →+* Qbar) (S : D → X → MvPolynomial ν K)
    (g : D → ∀ i, Z i) (B : I → Finset Plane) :
    liftPoly i (attach g B S) = attach g B (lifted i S) := by
  funext x
  by_cases hx : ∀ u, ∀ j, x.2 u j = g x.1.1 u
  · simp only [liftPoly,Function.comp_apply,attach,lifted,ite_eq_left hx]
  simp only [liftPoly,Function.comp_apply,attach,ite_eq_right hx,map_zero]

theorem integral_attach (hs : ∀ d x j, IsIntegral ℤ ((S d x).coeff j))
    (g : D → ∀ i, Z i) (B : I → Finset Plane) :
    ∀ x j, IsIntegral ℤ ((attach g B S x).coeff j) := by
  intro x j
  unfold attach
  split
  · exact hs _ _ _
  simp only [AddMonoidAlgebra.coeff_zero]
  exact isIntegral_zero

variable [Fintype I] [Fintype D] [∀ i, Fintype (Z i)] [Fintype X]

theorem whole_eq (i : K →+* Qbar) (H : Family ν Qbar) (w : ν → ℝ)
    (a : Plane) (L : Layout Plane X) (S : D → X → MvPolynomial ν K)
    (g : D → ∀ i, Z i) (B : I → Finset Plane) :
    whole (H.price w) a L g B (lifted i S) =
      value i H (arrange a L D Z B) (attach g B S) w := by
  rw [whole,← lifted_attach]
  rfl

theorem restricted_eq (i : K →+* Qbar) (H : Family ν Qbar) (w : ν → ℝ)
    (a : Plane) (L : Layout Plane X) (S : D → X → MvPolynomial ν K)
    (g : D → ∀ i, Z i) (B : I → Finset Plane) (h : D → Fin (k+1)) :
    restricted (H.price w) a L g B (lifted i S) h =
      value i H ((arrange a L D Z B).pow k) (slice read k h (attach g B S)) w / k := by
  rw [restricted,← lifted_attach,← lift_slice]
  rfl

end
end Erdos366.Rear
