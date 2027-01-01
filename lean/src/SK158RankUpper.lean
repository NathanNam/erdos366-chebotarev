import SK139Depth
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
namespace Erdos366.Skeleton.Neutral
open scoped Classical
open Erdos366.Skeleton.Depths Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000


variable {K I : Type} [Field K] [Fintype I] {N : ℕ}

/-- Distinct last pivots have linearly independent witnesses. -/
private theorem pivotWitnessLI (s : Finset (Fin N)) (v : ↥s → Fin N → K)
    (hn : ∀ j, v j j.val ≠ 0) (hz : ∀ j i, j.val < i → v j i = 0) :
    LinearIndependent K v := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha j
  by_contra hj
  let A := univ.filter (fun i => a i ≠ 0)
  have ha' : A.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  obtain ⟨k,hk,hmax⟩ := exists_max_image A (fun i => i.val) ha'
  have he := congrFun ha k.val
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at he
  rw [sum_eq_single_of_mem k (mem_univ _)] at he
  · exact mul_ne_zero (mem_filter.mp hk).2 (hn k) he
  · intro i _ hik
    by_cases hi : a i = 0
    · rw [hi,zero_mul]
    · have hlt : i.val < k.val :=
        lt_of_le_of_ne (hmax i (mem_filter.mpr ⟨mem_univ _,hi⟩)) (fun e => hik (Subtype.ext e))
      rw [hz i _ hlt,mul_zero]

/-- The last-pivot count is at most the size of any spanning family. -/
theorem lastPivotUpper (V : Submodule K (Fin N → K)) (r : I → Fin N → K)
    (hs : Submodule.span K (Set.range r) = V) : (pivots V).card ≤ Fintype.card I := by
  have hw (j : ↥(pivots V)) :
      ∃ v ∈ V, v j.val ≠ 0 ∧ ∀ i, j.val < i → v i = 0 := (mem_filter.mp j.property).2
  choose v hm hn hz using hw
  have hle : Submodule.span K (Set.range v) ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact hm j
  have h := Submodule.finrank_mono hle
  rw [finrank_span_eq_card (pivotWitnessLI _ v hn hz), Fintype.card_coe] at h
  apply h.trans
  rw [← hs]
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  exact Fintype.card_range_le r

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.lastPivotUpper
