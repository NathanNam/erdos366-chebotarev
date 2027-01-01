import SK209Rotate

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

variable {ν F J X : Type} [Field F]
open MvPolynomial

/-- A phase on the original variables is compatible with specializing
the extra variable at one. No torsion assumption is needed here. -/
theorem specialize209 (χ : ν → F) (P : MvPolynomial (Option ν) F) :
    Polynomial.eval 1 (optionEquivLeft F ν (spin209 (lift209 χ) P)) =
      spin209 χ (Polynomial.eval 1 (optionEquivLeft F ν P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [spin209]
  | add P Q h₁ h₂ =>
    unfold spin209 at *
    simp only [map_add,Polynomial.eval_add,h₁,h₂]
  | mul_X P i h =>
    unfold spin209 at *
    simp [lift209] at h
    cases i <;> simp [lift209, h]

theorem one209 [Fintype J] (χ : J → ν → F)
    (S : X → MvPolynomial ν F) (T : X → MvPolynomial (Option ν) F) (he : atOne T = S) :
    atOne (tpi fun j => spin209 (lift209 (χ j)) ∘ T) =
      tpi fun j => spin209 (χ j) ∘ S := by
  subst S
  funext x
  simp only [atOne,tpi,Function.comp_apply,map_prod,Polynomial.eval_prod,specialize209]

theorem tensorNe209 [Fintype J] (χ : J → ν → F) (hχ : ∀ j, phases209 (χ j))
    (S : X → MvPolynomial ν F) (hs : S ≠ 0) :
    (tpi fun j => spin209 (χ j) ∘ S) ≠ 0 := by
  have hx (j) := Function.ne_iff.mp ((spinNe209 (hχ j) S).mpr hs)
  choose x h using hx
  exact Function.ne_iff.mpr ⟨x, Finset.prod_ne_zero_iff.mpr fun j _ => h j⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.specialize209
#print axioms Erdos366.Skeleton.Neutral.one209
#print axioms Erdos366.Skeleton.Neutral.tensorNe209
