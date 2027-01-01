import AK21Offsets

namespace Erdos366.Skeleton.Neutral
open scoped Classical
open NumberField OAI.NumberTheory.Beal
open Erdos366.ManyBlocks Erdos366.BlockFlag Erdos366.TwoBlocks Erdos366.HeadBlock

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 7500

/-- Cut a monotone index at the boundary before block k. This includes
both an empty initial segment and an empty last block. -/
theorem boundary182 {m : ℕ} (r : Fin m → ℕ) (hr : Monotone r) (k : ℕ) :
    ∃ a : ℕ, a ≤ m ∧ ∀ i : Fin m, r i < k ↔ i.val < a := by
  let T := Finset.univ.filter (fun i => r i < k)
  by_cases hn : T.Nonempty
  · let a := T.max' hn
    have ha : r a < k := (Finset.mem_filter.mp (T.max'_mem hn)).2
    refine ⟨a.val+1, a.isLt, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
    · have h : i ≤ a := Finset.le_max' T i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
      exact Nat.lt_succ_of_le h
    · exact (hr (show i ≤ a from Nat.le_of_lt_succ hi)).trans_lt ha
  · refine ⟨0, Nat.zero_le _, fun i => ⟨fun hi => ?_, fun hi => (Nat.not_lt_zero _ hi).elim⟩⟩
    exact (hn ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩).elim

variable {A : Type} [CommRing A] {a c : ℕ}

theorem unitParts182 (X : Mat a A) (Y : Mat c A) (h : IsUnit (two X Y)) :
    IsUnit X ∧ IsUnit Y := by
  have h' : IsUnit (Matrix.fromBlocks X 0 0 Y) := by
    have h'' := h.map (Matrix.reindexRingEquiv A (layout a c)).symm
    simpa only [two, RingEquiv.symm_apply_apply] using h''
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₂₁] at h'
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_left h'),
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_right h')⟩

theorem partition182 (R : Mat (a+c) A)
    (h : ∀ i : Fin a, ∀ j : Fin c, R (Fin.castAdd c i) (Fin.natAdd a j) = 0 ∧
      R (Fin.natAdd a j) (Fin.castAdd c i) = 0) :
    two (R.submatrix (Fin.castAdd c) (Fin.castAdd c))
        (R.submatrix (Fin.natAdd a) (Fin.natAdd a)) = R := by
  ext i j
  obtain ⟨u,rfl⟩ := (layout a c).surjective i
  obtain ⟨v,rfl⟩ := (layout a c).surjective j
  rw [two_entry]
  cases u with
  | inl i =>
    cases v with
    | inl j => rfl
    | inr j => exact (h i j).1.symm
  | inr i =>
    cases v with
    | inl j => exact (h j i).2.symm
    | inr j => rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.boundary182
#print axioms Erdos366.Skeleton.Neutral.unitParts182
#print axioms Erdos366.Skeleton.Neutral.partition182
