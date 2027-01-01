import SK197Limit
import SK196End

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

variable {K A ν X : Type} [Field K] [Field A]

theorem integral197 (i : K →+* A) {F : MvPolynomial ν K} (hF : F ∈ intPoly ν K) :
    MvPolynomial.map i F ∈ intPoly ν A := by
  obtain ⟨G,rfl⟩ := hF
  induction G using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.map_C,MvPolynomial.map_C]
    exact intPoly_C (IsIntegral.map i.toIntAlgHom a.2)
  | add f g hf hg =>
    rw [map_add,map_add]
    exact (intPoly ν A).add_mem hf hg
  | mul_X f j hf =>
    rw [map_mul,map_mul,MvPolynomial.map_X,MvPolynomial.map_X]
    exact (intPoly ν A).mul_mem hf (intPoly_X j)

def extend197 (i : K →+* A) (T : Gauss.Trial K ν X) : Gauss.Trial A ν X where
  env := T.env
  tap := T.tap
  S := T.S
  idx := T.idx
  site := T.site
  coeff := fun s j x => MvPolynomial.map i (T.coeff s j x)
  sep := T.sep
  unit := by
    intro s
    obtain ⟨j,hj⟩ := T.unit s
    exact ⟨j, fun x => by rw [hj,map_one]⟩
  integral := fun s j x => integral197 i (T.integral s j x)

theorem price197 [Finite ν] [Finite X] (D : PairData181)
    (i : K →+* A) (e : A →+* Qbar)
    (T : Gauss.Trial K ν X) (p : PriceAt D.r.field) (w : ν → ℝ) :
    (extend197 i T).price (restrict196 D.r.arena e) p w =
    T.price (restrict196 D.r.arena (e.comp i)) p w := by
  have he : (restrict196 D.r.arena (e.comp i)).eval w =
      ((restrict196 D.r.arena e).eval w).comp (MvPolynomial.map i) := by
    rw [evalRestrict196,evalRestrict196, RingHom.comp_assoc]
    apply RingHom.ext
    intro F
    simp only [RingHom.comp_apply,MvPolynomial.map_map]
  unfold Gauss.Trial.price Gauss.Trial.body
  have hl (s : T.S) : (extend197 i T).leg (restrict196 D.r.arena e) p w s =
      T.leg (restrict196 D.r.arena (e.comp i)) p w s := by
    unfold Gauss.Trial.leg
    simp only [he,RingHom.comp_apply]
    rfl
  change (Body.view p.lab T.tap + ∑ s : T.S, ((extend197 i T).leg (restrict196 D.r.arena e) p w s).atSite (T.site s)).cost T.env = _
  simp only [hl]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.integral197
#print axioms Erdos366.Skeleton.Neutral.extend197
#print axioms Erdos366.Skeleton.Neutral.price197
