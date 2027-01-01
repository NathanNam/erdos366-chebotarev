import SK226End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open PowerPrice

/-- Descend the signal coefficients themselves, not just the coefficients
of their powers. The transported trial retains every original variable. -/
theorem rigField250 {K X S : Type} [Field K] [NumberField K] {ι : S → Type}
    [Fintype S] [∀ s, Fintype (ι s)] [Finite X] [Nonempty X]
    (R : PowerPrice.Rig (AlgebraicClosure K) X ι) (U : Finset (AlgebraicClosure K)) :
    ∃ F : IntermediateField K (AlgebraicClosure K), FiniteDimensional K F ∧
      (∀ z ∈ U, z ∈ F) ∧ ∃ B : PowerPrice.Rig F X ι,
      (∀ s t x, F.val.toRingHom (B.coeff s t x) = R.coeff s t x) ∧
      extend197 F.val.toRingHom B.trial = R.trial := by
  let c : (Sigma ι × X) → AlgebraicClosure K := fun w => R.coeff w.1.1 w.1.2 w.2
  let V := (U : Set (AlgebraicClosure K)) ∪ Set.range c
  have hv : V.Finite := U.finite_toSet.union (Set.finite_range c)
  let : Finite V := hv.to_subtype
  let F := IntermediateField.adjoin K V
  have hF : FiniteDimensional K F := IntermediateField.finiteDimensional_adjoin
    (fun z _ => Algebra.IsIntegral.isIntegral (R := K) z)
  refine ⟨F, hF, fun z hz => IntermediateField.subset_adjoin _ _ (Or.inl hz), ?_⟩
  let b : ∀ s, ι s → X → F := fun s t x =>
    ⟨R.coeff s t x, IntermediateField.subset_adjoin _ _ (Or.inr ⟨(⟨s,t⟩,x),rfl⟩)⟩
  have hi (s : S) (t : ι s) (x : X) : IsIntegral ℤ (b s t x) := by
    apply (isIntegral_algHom_iff F.val.toRingHom.toIntAlgHom F.val.toRingHom.injective).mp
    exact R.integral s t x
  let B : Rig F X ι := {
    env := R.env
    tap := R.tap
    top := R.top
    coeff := b
    tap_zero := R.tap_zero
    integral := hi }
  have hb : ∀ s t x, F.val.toRingHom (B.coeff s t x) = R.coeff s t x := fun _ _ _ => rfl
  refine ⟨B,hb,?_⟩
  have he : (fun s k x => MvPolynomial.map F.val.toRingHom (B.trial.coeff s k x)) =
      R.trial.coeff := by
    funext s k x
    simp only [Rig.trial, map_mul, map_pow, Rig.signal, map_sum, sig, MvPolynomial.map_X,
      MvPolynomial.map_C]
    unfold PowerPrice.mark
    split <;> simp <;> rfl
  simp only [extend197, he]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rigField250
