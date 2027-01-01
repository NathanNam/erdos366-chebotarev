import R59Lift
import R59Uniform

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
open Erdos366.Prices.Cut
variable [Fintype I] [Fintype D] [∀ i, Fintype (Z i)] [Fintype X]
variable [Nonempty D] [∀ i, Nonempty (Z i)]

/-- The count deficit for a maximizing histogram of the actual recorded
polynomial tensor. Neither a price increment nor a conversion is assumed. -/
theorem deficit (i : K →+* Qbar) (H : Family ν Qbar) (w : ν → ℝ)
    (L : Layout Plane X) (hs : separated S) (b : Plane) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (a : Plane) (g : D ≃ (∀ i, Z i)) (B : I → Finset Plane)
      {k : ℕ} {h : D → Fin (k+1)} {e r : ℝ}, 0 < k → r ≤ dist a b → e ≤ 1/r →
      Best i H (arrange a L D Z B) (attach g B S) w read k h e →
      r * (Real.log (Fintype.card D) - Real.log (wordsOf h).card / k) ≤ 2*C + 1/r := by
  obtain ⟨C,hC,hc⟩ := uniform (H.price w) L (separated_lift i hs) b
  refine ⟨C,hC,?_⟩
  intro a g B k h e r hk hr he hb
  obtain ⟨h1,h2⟩ := hc a g B
  have hh := hb.2.1
  specialize h2 hk hh
  rw [whole_eq] at h1
  rw [restricted_eq] at h2
  exact price_deficit (H.price w) a b hb hr he (increment (H.price w) a b g B hk hh) h1 h2

end
end Erdos366.Rear
