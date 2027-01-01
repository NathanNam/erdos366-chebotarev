import SK226Pad
import OAI.NumberTheory.Beal.Gauss.Dominance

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

variable {F B ν X : Type} [Field F] [Field B]

/-- The listening layout is preserved. The total at every listening and gear label
is obtained simply by renaming the coefficients of the old total. -/
theorem padTape226 [Finite X] (Y : Gauss.Trial F ν X) (R : Rows X) (r : ℝ) :
    ((padTrial226 Y).tape R r).total = MvPolynomial.rename some ∘ (Y.tape R r).total := by
  let := Fintype.ofFinite X
  funext j
  erw [Fam.total_apply, Function.comp_apply, Fam.total_apply, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (Fam.view (MvPolynomial (Option ν) F) (Y.listen R r)).coeff x j.1 *
    (∏ s, MvPolynomial.rename some (Y.coeff s (j.2 s) x)) =
    MvPolynomial.rename some ((Fam.view (MvPolynomial ν F) (Y.listen R r)).coeff x j.1 *
      (∏ s, Y.coeff s (j.2 s) x))
  rw [map_mul, map_prod]
  dsimp only [Fam.view, Fam.basis]
  split
  · rw [map_one]
  · rw [map_zero]

/-- The retained variables are the padded arena's variables at `some`, with no
identification of the two arenas' enumerations. -/
theorem padEval226 [Finite ν] (a : Arena F B) (w : ν → ℝ) (P : MvPolynomial ν F) :
    a.eval (pad w) (MvPolynomial.rename some P) =
      MvPolynomial.eval₂Hom a.emb (fun i => a.x (pad w) (some i)) P := by
  induction P using MvPolynomial.induction_on with
  | C u => simp
  | add P Q hP hQ => rw [map_add,map_add,map_add,hP,hQ]
  | mul_X P i hP => simp [hP]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.padTape226
#print axioms Erdos366.Skeleton.Neutral.padEval226
