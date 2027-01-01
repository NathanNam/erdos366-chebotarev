import SK139Depth
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
namespace Erdos366.Skeleton.Neutral
open scoped Classical
open Erdos366.Skeleton.Depths Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000


variable {K I H : Type} [Field K] [Fintype I] {N : ℕ}
  (V : Submodule K (Fin N → K)) (r : I → Fin N → K) (f : I → H)
  (c : Fin N → H) (π : H → ℕ)

/-- Among vectors with no later components, testing a block on just its
last pivots detects every nonzero restriction to this block. -/
private theorem pivotDetect (hπ : Function.Injective π)
    (hc : ∀ i j, π (c i) < π (c j) → i < j) (h : H)
    (v : Fin N → K) (hv : v ∈ V)
    (hz : ∀ j, π h < π (c j) → v j = 0)
    (hp : ∀ j ∈ pivots V, c j = h → v j = 0) :
    ∀ j, c j = h → v j = 0 := by
  intro j hj
  by_contra hne
  let A := univ.filter (fun k => c k = h ∧ v k ≠ 0)
  have ha : A.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,hj,hne⟩⟩
  obtain ⟨k,hk,hm⟩ := exists_max_image A id ha
  obtain ⟨he,hn⟩ := (mem_filter.mp hk).2
  apply hn
  refine hp k (mem_filter.mpr ⟨mem_univ _,v,hv,hn,?_⟩) he
  intro i hi
  rcases lt_trichotomy (π h) (π (c i)) with hl|heq|hg
  · exact hz i hl
  · by_contra hx
    exact hi.not_ge (hm i (mem_filter.mpr ⟨mem_univ _,hπ heq.symm,hx⟩))
  · exact (hi.asymm (hc i k (by rwa [he]))).elim

/-- Active rows in one block stay independent after projection to their
block's last pivots, so their number bounds the pivot count from below. -/
theorem lastPivotLower (hπ : Function.Injective π)
    (hc : ∀ i j, π (c i) < π (c j) → i < j)
    (hs : Submodule.span K (Set.range r) = V)
    (hz : ∀ i j, π (f i) < π (c j) → r i j = 0)
    (hi : ∀ h, LinearIndependent K
      (fun i : {i // f i = h} => fun j : {j // c j = h} => r i.val j.val)) (h : H) :
    Fintype.card {i // f i = h} ≤ ((pivots V).filter (fun j => c j = h)).card := by
  let s := (pivots V).filter (fun j => c j = h)
  suffices li : LinearIndependent K
      (fun i : {i // f i = h} => fun j : ↥s => r i.val j.val) by
    simpa only [Module.finrank_pi,Fintype.card_coe] using li.fintype_card_le_finrank
  apply Fintype.linearIndependent_iff.mpr
  intro a ha
  let v := ∑ i : {i // f i = h}, a i • r i.val
  have hv : v ∈ V := by
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    rw [← hs]
    exact Submodule.subset_span ⟨i.val,rfl⟩
  have later (j) (hj : π h < π (c j)) : v j = 0 := by
    simp only [v,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact sum_eq_zero fun i _ => by rw [hz _ _ (by rwa [i.property]),mul_zero]
  have probe (j) (hj : j ∈ pivots V) (he : c j = h) : v j = 0 := by
    simpa only [v,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] using
      congrFun ha (⟨j,mem_filter.mpr ⟨hj,he⟩⟩ : ↥s)
  apply Fintype.linearIndependent_iff.mp (hi h) a
  funext j
  simpa only [v,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] using
    pivotDetect V c π hπ hc h v hv later probe j.val j.property

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.lastPivotLower
