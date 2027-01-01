import SK209RPrice

namespace Erdos366.Skeleton.Neutral
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Prices.Laws
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
local notation "Qbar" => AlgebraicClosure ℚ

open NumberField Erdos366.Prices.Cut Erdos366.Prices.LocalCost Erdos366.Prices.Other
open scoped BigOperators

variable {ν F B X J : Type} [Field F] [Field B] [Finite ν] [Finite X] [Fintype J]

/-- Both states scale by the same integer under a product of rotations.
The deformed tensor needs only to be nonzero, with no integrality of
its coefficients. -/
theorem priceCopies209 (χ : J → ν → F) (hχ : ∀ j, phases209 (χ j))
    {a : Gauss.Arena F B} {p : PriceAt B} (hg : Good a p)
    (L : Layout Plane X) (w : ν → ℝ) (P : X → MvPolynomial ν F) (hne : P ≠ 0) :
    p.price.real (Layout.pi (fun _ : J => L))
      (a.eval w ∘ tpi (fun j => spin209 (χ j) ∘ P)) =
      Fintype.card J * p.price.real L (a.eval w ∘ P) := by
  have e : a.eval w ∘ tpi (fun j => spin209 (χ j) ∘ P) =
      tpi (fun j => a.eval w ∘ spin209 (χ j) ∘ P) := by
    funext x
    simp [tpi]
  rw [e,p.price.real_tpi _ (fun j => Gauss.eval_ne (hg.inj _)
    ((spinNe209 (hχ j) P).mpr hne))]
  calc
    _ = ∑ _j : J, p.price.real L (a.eval w ∘ P) :=
      Finset.sum_congr rfl (fun j _ => spinPrice209 (hχ j) hg L w P)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.priceCopies209
