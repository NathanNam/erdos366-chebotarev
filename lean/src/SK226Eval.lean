import SK226Pad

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


open PowerPrice
variable {F A ν X : Type} [Field F] [Field A]

def sign226 (F : Type) [Field F] (d : ν → Bool) (j : ν) : F :=
  if d j then -1 else 1

theorem root226 (d : ν → Bool) : phases209 (sign226 F d) := by
  intro j
  exact ⟨2,by decide,by unfold sign226;split <;> ring⟩

theorem eval226 (i : F →+* A) (τ : A →+* ℂ) (d : ν → Bool)
    (z : Option ν → ℂ) (P : MvPolynomial ν F) :
    MvPolynomial.eval₂Hom (τ.comp i)
      (fun o => (τ.comp i) (lift209 (sign226 F d) o) * z o)
      (MvPolynomial.rename some P) =
    MvPolynomial.eval₂Hom τ (fun j => if d j then -z (some j) else z (some j))
      (MvPolynomial.map i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | mul_X a j ha =>
    rw [map_mul,map_mul,map_mul,map_mul,ha,MvPolynomial.rename_X,MvPolynomial.map_X,
      MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_X']
    cases h : d j <;> simp [lift209,sign226,h]

def size226 (Y : Gauss.Trial F ν X) (τ : F →+* ℂ) (u : ν → ℂ) (x : X) : ℝ :=
  ∑ᶠ k, ‖MvPolynomial.eval₂Hom τ u (Y.gears.coeff x k)‖ ^ 2

theorem extendSize226 (Y : Gauss.Trial F ν X) (i : F →+* A) (τ : A →+* ℂ)
    (d : ν → Bool) (z : Option ν → ℂ) (x : X) :
    (∑ᶠ k, ‖MvPolynomial.eval₂Hom (τ.comp i)
      (fun o => (τ.comp i) (lift209 (sign226 F d) o) * z o)
      (padW226 Y x k)‖^2) =
    size226 (extend197 i Y) τ (fun j => if d j then -z (some j) else z (some j)) x := by
  unfold size226
  apply finsum_congr
  intro k
  have ht : (extend197 i Y).gears.coeff x k = MvPolynomial.map i (Y.gears.coeff x k) := by
    change (∏ s : Y.S, MvPolynomial.map i (Y.coeff s (k s) x)) =
      MvPolynomial.map i (∏ s : Y.S, Y.coeff s (k s) x)
    rw [map_prod]
  rw [ht,padW226,eval226]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sign226
#print axioms Erdos366.Skeleton.Neutral.root226
#print axioms Erdos366.Skeleton.Neutral.eval226
#print axioms Erdos366.Skeleton.Neutral.size226
#print axioms Erdos366.Skeleton.Neutral.extendSize226
