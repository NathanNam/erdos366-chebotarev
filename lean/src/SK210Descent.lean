import SK197Extend
import SK196Descent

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


/-- A polynomial whose coefficients lift along a field embedding lifts
as an integral polynomial if the original coefficients are integral. -/
theorem liftPoly210 {F A ν : Type} [Field F] [Field A] (i : F →+* A)
    {P : MvPolynomial ν A} (hi : P ∈ intPoly ν A)
    (h : ∀ z ∈ P.coeffs, z ∈ Set.range i) :
    ∃ Q : MvPolynomial ν F, MvPolynomial.map i Q = P ∧ Q ∈ intPoly ν F := by
  let j := (integralClosure ℤ F).toSubring.subtype
  have hraw : P ∈ Set.range (MvPolynomial.map (i.comp j)) := by
    apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
    intro z hz
    obtain ⟨b,hb⟩ := h z hz
    have hbi : IsIntegral ℤ b := by
      apply (isIntegral_algHom_iff i.toIntAlgHom i.injective).mp
      change IsIntegral ℤ (i b)
      rw [hb]
      obtain ⟨d,_,hd⟩ := MvPolynomial.mem_coeffs_iff.mp hz
      rw [hd]
      exact intPoly_coeff hi d
    exact ⟨⟨b,hbi⟩,hb⟩
  obtain ⟨p,hp⟩ := hraw
  exact ⟨MvPolynomial.map j p, by rw [MvPolynomial.map_map,hp], ⟨p,rfl⟩⟩

/-- Keep the same environment, sites, views, and all dependent index types.
The chosen unit at each site survives by injectivity. -/
theorem liftTrial210 {F A ν X : Type} [Field F] [Field A] (i : F →+* A)
    (T : Gauss.Trial A ν X) (h : ∀ s j x, ∀ z ∈ (T.coeff s j x).coeffs, z ∈ Set.range i) :
    ∃ B : Gauss.Trial F ν X, extend197 i B = T := by
  choose C hc hi using fun s j x => liftPoly210 i (T.integral s j x) (h s j x)
  have hu : ∀ s, ∃ k, ∀ x, C s k x = 1 := by
    intro s
    obtain ⟨k,hk⟩ := T.unit s
    refine ⟨k,fun x => MvPolynomial.map_injective i i.injective ?_⟩
    rw [hc,hk,map_one]
  let B : Gauss.Trial F ν X := {
    env := T.env
    tap := T.tap
    S := T.S
    idx := T.idx
    site := T.site
    coeff := C
    sep := T.sep
    unit := hu
    integral := hi }
  refine ⟨B,?_⟩
  have e : (fun s j x => MvPolynomial.map i (C s j x)) = T.coeff :=
    funext fun s => funext fun j => funext fun x => hc s j x
  simp only [extend197, B, e]

/-- Descend one fixed trial together with any prescribed finite set of
extra elements. Finite support suffices even for an infinite variable set. -/
theorem descent210 {K ν X : Type} [Field K] [NumberField K] [Finite X]
    (T : Gauss.Trial (AlgebraicClosure K) ν X) (U : Finset (AlgebraicClosure K)) :
    ∃ F : IntermediateField K (AlgebraicClosure K), FiniteDimensional K F ∧
      (∀ z ∈ U, z ∈ F) ∧ ∃ B : Gauss.Trial F ν X, extend197 F.val.toRingHom B = T := by
  let J := Σ s : T.S, Σ j : T.idx s, Σ x : X, ↥(T.coeff s j x).coeffs
  let c : J → AlgebraicClosure K := fun w => w.2.2.2.val
  let S := (U : Set (AlgebraicClosure K)) ∪ Set.range c
  have hs : S.Finite := U.finite_toSet.union (Set.finite_range c)
  let : Finite S := hs.to_subtype
  let F := IntermediateField.adjoin K S
  have hF : FiniteDimensional K F := IntermediateField.finiteDimensional_adjoin
    (fun z _ => Algebra.IsIntegral.isIntegral (R := K) z)
  refine ⟨F,hF,fun z hz => IntermediateField.subset_adjoin _ _ (Or.inl hz),?_⟩
  apply liftTrial210
  intro s j x z hz
  have h : z ∈ F := IntermediateField.subset_adjoin _ _
    (Or.inr ⟨⟨s,j,x,⟨z,hz⟩⟩,rfl⟩)
  exact ⟨⟨z,h⟩,rfl⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.liftPoly210
#print axioms Erdos366.Skeleton.Neutral.liftTrial210
#print axioms Erdos366.Skeleton.Neutral.descent210
