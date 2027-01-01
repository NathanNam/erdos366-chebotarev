import Q18Defs

namespace Erdos366.Flag
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {E : Type} [Field E] {J V : Type} [AddCommGroup V] [Module E V]
variable [Fintype J] {q : J → ℕ} {b c : J → V}

/-- Coordinates of an element of one level, extended by zero off the level. -/
theorem path_coords (l : ℕ) {w : V} (h : w ∈ level E q l b) :
    ∃ d : J → E, (∀ j, q j < l → d j = 0) ∧ w = ∑ j, d j • b j := by
  obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp h
  let d := fun j => if hj : l ≤ q j then u ⟨j,hj⟩ else 0
  refine ⟨d, fun j hj => dite_eq_right (not_le.mpr hj), ?_⟩
  let s := Finset.univ.filter (fun j => l ≤ q j)
  calc
    w = ∑ j : {a // l ≤ q a}, d j.val • b j.val := by
      rw [← hu]
      exact Finset.sum_congr rfl fun j _ => by simp [d,j.property]
    _ = ∑ j ∈ s, d j • b j :=
      (s.sum_subtype (p := fun j => l ≤ q j) (fun j => by simp [s])
        (fun j => d j • b j)).symm
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have hn : ¬ l ≤ q j := fun a => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩)
      simp [d, hn]

/-- For two adapted bases differing in one entry, that entry has a nonzero
coefficient along the old entry. This applies in both directions. -/
theorem path_single (h : Moves E q b c) (i : J) (he : ∀ j, j ≠ i → c j = b j) :
    Single E q b c := by
  have hm : c i ∈ level E q (q i) b := by
    rw [h.2.2]
    exact Submodule.subset_span ⟨⟨i,le_rfl⟩,rfl⟩
  obtain ⟨d,hd,hw⟩ := path_coords (q i) hm
  refine ⟨i,d,?_,hd,he,hw⟩
  intro hz
  apply h.2.1.notMem_span i
  rw [hw]
  apply Submodule.sum_mem
  intro j _
  by_cases hj : j = i
  · simp [hj,hz]
  · apply Submodule.smul_mem
    exact Submodule.subset_span ⟨j,hj,he j hj⟩

/-- Replacing a row within its level by a row with nonzero diagonal
coefficient preserves all level spans. -/
theorem path_update [DecidableEq J] (hb : LinearIndependent E b) (i : J)
    (w : V) (hw : w ∈ level E q (q i) b)
    (d : J → E) (hd : d i ≠ 0) (he : w = ∑ j, d j • b j) :
    Moves E q b (Function.update b i w) := by
  have hl : LinearIndependent E (Function.update b i w) := by
    refine hb.update i w ⟨1,mem_nonZeroDivisors_iff_ne_zero.mpr one_ne_zero,
      Finsupp.equivFunOnFinite.symm d,mem_nonZeroDivisors_iff_ne_zero.mpr hd,?_⟩
    rw [one_smul, he, Finsupp.linearCombination_apply_of_mem_supported E (s:=Finset.univ)]
    · exact Finset.sum_congr rfl fun j _ => rfl
    · simp
  refine ⟨hb,hl,fun l => Eq.symm ?_⟩
  unfold level
  let := Module.Finite.span_of_finite E (Set.finite_range (fun j : {a // l ≤ q a} => b j.val))
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨j,hj⟩,rfl⟩
    change Function.update b i w j ∈ level E q l b
    by_cases hji : j = i
    · subst j
      rw [Function.update_self]
      have hle : level E q (q i) b ≤ level E q l b := by
        apply Submodule.span_le.mpr
        rintro _ ⟨⟨k,hk⟩,rfl⟩
        exact Submodule.subset_span ⟨⟨k,hj.trans hk⟩,rfl⟩
      exact hle hw
    · rw [Function.update_of_ne hji]
      exact Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩
  · let incl := fun j : {a // l ≤ q a} => j.val
    exact (finrank_span_eq_card (hl.comp incl Subtype.val_injective)).trans
      (finrank_span_eq_card (hb.comp incl Subtype.val_injective)).symm

end
end Erdos366.Flag
