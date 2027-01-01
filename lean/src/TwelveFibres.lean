import CostOrbitNorm

namespace Global366.Twelve
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset Real NumberField Polynomial IntermediateField Module
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open IntermediateField.AdjoinSimple
/- Adapted from Mathlib/RingTheory/Norm/Basic.lean, Apache 2.0, by Anne Baanen.
   Evaluate the linear factor at an arbitrary target in the closed field. -/
variable {K L E F : Type} [Field K] [Field L] [Field E] [Field F]
    [Algebra K L] [Algebra K F] [Algebra K E]

theorem simple_prod (pb : PowerBasis K L) (z : F)
    (hE : ((minpoly K pb.gen).map (algebraMap K F)).Splits) (hfx : IsSeparable K pb.gen) :
    ((minpoly K pb.gen).map (algebraMap K F)).eval z =
      (@Finset.univ _ (PowerBasis.AlgHom.fintype pb)).prod fun σ => z - σ pb.gen := by
  let := Classical.decEq F
  rw [hE.eval_eq_prod_roots_of_monic ((minpoly.monic pb.isIntegral_gen).map _)]
  rw [@Fintype.prod_equiv (L →ₐ[K] F) _ _ (PowerBasis.AlgHom.fintype pb) _ _ pb.liftEquiv'
    (fun σ => z - σ pb.gen) (fun x => z - x) ?_]
  · rw [Finset.prod_mem_multiset, Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr]
    · exact nodup_roots (.map hfx)
    · intro x; rfl
  · intro σ; simp only [PowerBasis.liftEquiv'_apply_coe]

theorem tower_prod [Algebra L F] [IsScalarTower K L F] [IsAlgClosed E]
    [Algebra.IsSeparable K F] [FiniteDimensional K F] (pb : PowerBasis K L) (z : E) :
    ∏ σ : F →ₐ[K] E, (z - σ (algebraMap L F pb.gen)) =
      ((@Finset.univ _ (PowerBasis.AlgHom.fintype pb)).prod
        fun σ : L →ₐ[K] E => z - σ pb.gen) ^ finrank L F := by
  have : FiniteDimensional L F := FiniteDimensional.right K L F
  have : Algebra.IsSeparable L F := Algebra.isSeparable_tower_top_of_isSeparable K L F
  let : Fintype (L →ₐ[K] E) := PowerBasis.AlgHom.fintype pb
  rw [Fintype.prod_equiv algHomEquivSigma (fun σ : F →ₐ[K] E => _) fun σ => z - σ.1 pb.gen,
    ← Finset.univ_sigma_univ, Finset.prod_sigma, ← Finset.prod_pow]
  · refine Finset.prod_congr rfl fun σ _ => ?_
    let : Algebra L E := σ.toRingHom.toAlgebra
    simp_rw [Finset.prod_const]
    congr
    exact AlgHom.card L F E
  · intro σ
    simp only [algHomEquivSigma, Equiv.coe_fn_mk, AlgHom.domRestrict, AlgHom.comp_apply,
      IsScalarTower.coe_toAlgHom']

theorem shift_prod [FiniteDimensional K F] [Algebra.IsSeparable K F] [IsAlgClosed E]
    (x : F) (z : E) :
    ∏ σ : F →ₐ[K] E, (z - σ x) =
      ((minpoly K x).map (algebraMap K E)).eval z ^ finrank K⟮x⟯ F := by
  let pb := adjoin.powerBasis (IsIntegral.of_finite K x)
  have hs : IsSeparable K pb.gen := Algebra.IsSeparable.isSeparable K _
  have hp := tower_prod (F:=F) pb z
  rw [← simple_prod pb z (IsAlgClosed.splits _) hs,
    ← minpoly.algebraMap_eq (algebraMap K⟮x⟯ F).injective] at hp
  exact hp

end
end Global366.Twelve
open Global366.Twelve
#print axioms simple_prod
#print axioms tower_prod
#print axioms shift_prod
