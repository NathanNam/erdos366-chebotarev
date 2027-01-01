import SK232Matrix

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


open scoped NumberField
omit [IsGalois ℚ E] [NumberField E]
variable {N : ℕ} (R : Matrix (Fin N) (Fin N) (𝓞 E))

theorem triangular1616 (hr : ∀ i j, i < j → R i j = 0) (hn : ∀ i, R i i ≠ 0)
    (i : Fin N) (u v : Fin N → 𝓞 E) :
    (∀ j, j ≤ i → u j = v j) ↔
      ∀ j, j ≤ i → R.mulVec u j = R.mulVec v j
    := by
  constructor
  · intro h j hj
    unfold Matrix.mulVec dotProduct
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases le_or_gt k j with hk|hk
    · rw [h k (hk.trans hj)]
    · change R j k * u k = R j k * v k
      rw [hr j k hk, zero_mul, zero_mul]
  intro h j hj
  by_contra hne
  let s := Finset.univ.filter (fun k => k ≤ i ∧ u k ≠ v k)
  have hs : s.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,hne⟩⟩
  let k := s.min' hs
  have hk : k ≤ i ∧ u k ≠ v k := (Finset.mem_filter.mp (s.min'_mem hs)).2
  have he := sub_eq_zero.mpr (h k hk.1)
  unfold Matrix.mulVec dotProduct at he
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single k] at he
  · exact hk.2 (mul_left_cancel₀ (hn k) (sub_eq_zero.mp he))
  · intro a _ ne
    rcases lt_or_gt_of_ne ne with ha|ha
    · have eq : u a = v a := by
        by_contra hv
        exact ha.not_ge (s.min'_le a (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,ha.le.trans hk.1,hv⟩))
      rw [eq,sub_self]
    · change R k a * u a - R k a * v a = 0
      rw [hr k a ha,zero_mul,zero_mul,sub_self]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.triangular1616
