import SK175Selected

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

open Finset Module
variable {K : Type} [Field K] {N : ℕ}

/-- For any ordering of the coordinates, distinct leading coordinates
give independent witnesses. Restriction to those same coordinates is
injective on the entire subspace, which proves the opposite bound. -/
theorem orderedRank179 (V : Submodule K (Fin N → K)) {α : Type} [LinearOrder α]
    (f : Fin N → α) (hf : Function.Injective f) :
    (univ.filter (fun i => ∃ v ∈ V, v i ≠ 0 ∧ ∀ j, f j < f i → v j = 0)).card =
      finrank K V := by
  let s := univ.filter (fun i => ∃ v ∈ V, v i ≠ 0 ∧ ∀ j, f j < f i → v j = 0)
  change s.card = finrank K V
  apply le_antisymm
  · have hw (i : ↥s) : ∃ v ∈ V, v i.val ≠ 0 ∧ ∀ j, f j < f i.val → v j = 0 :=
      (mem_filter.mp i.property).2
    choose v hm hn hz using hw
    have hli : LinearIndependent K v := by
      apply Fintype.linearIndependent_iff.mpr
      intro a he i
      by_contra hi
      let A := univ.filter (fun j => a j ≠ 0)
      have hA : A.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
      obtain ⟨k,hk,hmin⟩ := exists_min_image A (fun j => f j.val) hA
      have ht := congrFun he k.val
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at ht
      rw [sum_eq_single_of_mem k (mem_univ _)] at ht
      · exact mul_ne_zero (mem_filter.mp hk).2 (hn k) ht
      · intro j _ hj
        by_cases ha : a j = 0
        · rw [ha,zero_mul]
        · have hlt : f k.val < f j.val := lt_of_le_of_ne
            (hmin j (mem_filter.mpr ⟨mem_univ _,ha⟩))
            (fun h => hj (Subtype.ext (hf h.symm)))
          rw [hz j _ hlt,mul_zero]
    have hs : Submodule.span K (Set.range v) ≤ V := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact hm j
    have h := Submodule.finrank_mono hs
    rwa [finrank_span_eq_card hli,Fintype.card_coe] at h
  · let test : V →ₗ[K] (↥s → K) :=
      { toFun := fun v i => v.val i.val
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective test := by
      apply (injective_iff_map_eq_zero _).mpr
      intro v hv
      apply Subtype.ext
      funext i
      change v.val i = 0
      by_contra hi
      let A := univ.filter (fun j => v.val j ≠ 0)
      have hA : A.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
      obtain ⟨k,hk,hmin⟩ := exists_min_image A f hA
      have hn := (mem_filter.mp hk).2
      have hs : k ∈ s := by
        refine mem_filter.mpr ⟨mem_univ _,v.val,v.property,hn,?_⟩
        intro j hj
        by_contra h
        exact hj.not_ge (hmin j (mem_filter.mpr ⟨mem_univ _,h⟩))
      exact hn (congrFun hv ⟨k,hs⟩)
    simpa only [Module.finrank_pi,Fintype.card_coe] using
      LinearMap.finrank_le_finrank_of_injective hinj

/-- The first and last pivot sets have the same size, even though the
sets themselves can be different. -/
theorem pivotCount179 (V : Submodule K (Fin N → K)) :
    (univ.filter (fun i => ∃ v ∈ V, Erdos366.Skeleton.Depths.first v i)).card =
      (pivots V).card := by
  exact (orderedRank179 V id Function.injective_id).trans
    (orderedRank179 V (fun j => OrderDual.toDual j) (fun _ _ h => h)).symm

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.orderedRank179
#print axioms Erdos366.Skeleton.Neutral.pivotCount179
