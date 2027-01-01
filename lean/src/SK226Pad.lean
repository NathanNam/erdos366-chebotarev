import SK210Trial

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

open OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Transcendence.Tensor
open Erdos366.Prices.Cut
variable {F ν X : Type} [Field F] (Y : Gauss.Trial F ν X)

/-- Rename the variables without changing the ring of integral coefficients. -/
theorem padInt226 {P : MvPolynomial ν F} (h : P ∈ intPoly ν F) :
    MvPolynomial.rename some P ∈ intPoly (Option ν) F := by
  obtain ⟨G,rfl⟩ := h
  induction G using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.map_C,MvPolynomial.rename_C]
    exact intPoly_C a.2
  | add f g hf hg =>
    rw [map_add,map_add]
    exact (intPoly (Option ν) F).add_mem hf hg
  | mul_X f j hf =>
    rw [map_mul,map_mul,MvPolynomial.map_X,MvPolynomial.rename_X]
    exact (intPoly (Option ν) F).mul_mem hf (intPoly_X _)

/-- The trial on the larger variable set ignores the distinguished variable. -/
def padTrial226 : Gauss.Trial F (Option ν) X where
  env := Y.env
  tap := Y.tap
  S := Y.S
  idx := Y.idx
  site := Y.site
  coeff := fun s j x => MvPolynomial.rename some (Y.coeff s j x)
  sep := Y.sep
  unit := by
    intro s
    obtain ⟨j,hj⟩ := Y.unit s
    exact ⟨j,fun x => by rw [hj,map_one]⟩
  integral := fun s j x => padInt226 (Y.integral s j x)

def padW226 (x : X) (k : Y.gears.idx) : MvPolynomial (Option ν) F :=
  MvPolynomial.rename some (Y.gears.coeff x k)

theorem padSpecialize226 (Q : MvPolynomial ν F) :
    Polynomial.eval 1 (MvPolynomial.optionEquivLeft F ν (MvPolynomial.rename some Q)) = Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp only [map_add, Polynomial.eval_add, hP, hQ]
  | mul_X P i hP => simp [hP]

theorem padOne226 (x : X) : atOne (padW226 Y x) = Y.gears.coeff x := by
  funext k
  exact padSpecialize226 _

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.padInt226
#print axioms Erdos366.Skeleton.Neutral.padTrial226
#print axioms Erdos366.Skeleton.Neutral.padW226
#print axioms Erdos366.Skeleton.Neutral.padSpecialize226
#print axioms Erdos366.Skeleton.Neutral.padOne226
