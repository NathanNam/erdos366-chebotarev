import Q18PathBasis

namespace Erdos366.Flag
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {E : Type} [Field E] [Infinite E] {J V : Type} [AddCommGroup V] [Module E V]
variable [Fintype J]

/-- Force two bases to agree at a new position. In the pencil bᵢ + t cᵢ
at most two parameters can destroy the exchange property, even if the
diagonal entry of the original transition is zero. -/
theorem common_row [DecidableEq J] {q : J → ℕ} {b c : J → V}
    (h : Moves E q b c) (i : J) :
    ∃ w : V, Moves E q b (Function.update b i w) ∧ Moves E q c (Function.update c i w) := by
  classical
  have hb : b i ∈ level E q (q i) b := Submodule.subset_span ⟨⟨i,le_rfl⟩,rfl⟩
  have hc : c i ∈ level E q (q i) c := Submodule.subset_span ⟨⟨i,le_rfl⟩,rfl⟩
  obtain ⟨a,_,ha⟩ := path_coords (q i) ((h.2.2 (q i)).symm ▸ hc : c i ∈ level E q (q i) b)
  obtain ⟨z,_,hz⟩ := path_coords (q i) (h.2.2 (q i) ▸ hb : b i ∈ level E q (q i) c)
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset ({-1 / a i, -z i} : Finset E)
  have hw : b i + t • c i ∈ level E q (q i) b := by
    apply Submodule.add_mem _ hb
    rw [h.2.2]
    exact Submodule.smul_mem _ _ hc
  refine ⟨b i + t • c i, ?_, ?_⟩
  · apply path_update h.1 i _ hw (fun j => (if j = i then 1 else 0) + t * a j)
    · simp only
      intro he
      by_cases h0 : a i = 0
      · simp [h0] at he
      · apply ht
        exact Finset.mem_insert.mpr (Or.inl ((eq_div_iff h0).mpr
          (neg_eq_iff_add_eq_zero.mpr he).symm))
    · simp [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, ← ha]
  · rw [h.2.2] at hw
    apply path_update h.2.1 i _ hw (fun j => z j + (if j = i then t else 0))
    · simp only
      intro he
      exact ht (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
        (neg_eq_iff_add_eq_zero.mpr he).symm)))
    · simp [add_smul, Finset.sum_add_distrib, ← hz]

/-- A filtered change of basis is a chain of single replacements.
The intermediate lists are independent and adapted to exactly the same
filtration, with the original index type and orders throughout. -/
theorem walk (q : J → ℕ) (R : (J → V) → (J → V) → Prop)
    (refl : ∀ a, LinearIndependent E a → R a a)
    (trans : ∀ a b c, R a b → R b c → R a c)
    (step : ∀ b c, Moves E q b c → Single E q b c → R b c)
    (b c : J → V) (h : Moves E q b c) : R b c := by
  classical
  suffices ∀ s : Finset J, ∀ a d, Moves E q a d → (∀ j, j ∉ s → a j = d j) → R a d from
    this Finset.univ b c h (fun j hj => False.elim (hj (Finset.mem_univ j)))
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro a d ha he
    rw [← show a = d from funext fun j => he j (Finset.notMem_empty j)]
    exact refl _ ha.1
  | @insert i s _ ih =>
    intro a d had he
    obtain ⟨w,hu,hv⟩ := common_row had i
    let u := Function.update a i w
    let v := Function.update d i w
    have huv : Moves E q u v := ⟨hu.2.1,hv.2.1,fun l =>
      (hu.2.2 l).symm.trans ((had.2.2 l).trans (hv.2.2 l))⟩
    have hvd : Moves E q v d := ⟨hv.2.1,hv.1,fun l => (hv.2.2 l).symm⟩
    apply trans a u d (step _ _ hu (path_single hu i fun _ hj => Function.update_of_ne hj ..))
    refine trans u v d (ih _ _ huv ?_) (step _ _ hvd (path_single hvd i
      fun _ hj => (Function.update_of_ne hj ..).symm))
    intro j hj
    by_cases hji : j = i
    · simp [u,v,hji]
    · simpa [u,v,hji] using he j (by simp [hj,hji])

end
end Erdos366.Flag
