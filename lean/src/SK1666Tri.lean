import SK185Jets
import SK1663Credit
import SK1663Last
import SK1594Retain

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


open Finset
omit [IsGalois ℚ E] [NumberField E]
set_option maxHeartbeats 750000
variable {N : ℕ} (R : Matrix (Fin N) (Fin N) (𝓞 E))

def through1666 : (Fin N → E) →ₗ[E] (Fin N → E) :=
  LinearMap.pi (read185 R)

theorem last1666 {z : Fin N → E} (hz : z ≠ 0) :
    ∃ i, z i ≠ 0 ∧ ∀ j, i < j → z j = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  let s := univ.filter (fun j => z j ≠ 0)
  have h : s.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨k,hk,hm⟩ := s.exists_max_image id h
  refine ⟨k,(mem_filter.mp hk).2,?_⟩
  intro j hj
  by_contra he
  exact hj.not_ge (hm j (mem_filter.mpr ⟨mem_univ _,he⟩))

variable (ht : ∀ i j, i < j → R i j = 0) (hn : ∀ i, (R i i : E) ≠ 0)

include ht hn in
theorem throughLast1666 {z : Fin N → E} {i : Fin N}
    (hz : z i ≠ 0) (hu : ∀ j, i < j → z j = 0) :
    through1666 R z i ≠ 0 ∧ ∀ j, i < j → through1666 R z j = 0 := by
  constructor
  · change (∑ k, z k * (R k i : E)) ≠ 0
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · exact mul_ne_zero hz (hn i)
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with h|h
      · simp [ht k i h]
      · rw [hu k h,zero_mul]
  · intro j hj
    change (∑ k, z k * (R k j : E)) = 0
    refine sum_eq_zero fun k _ => ?_
    rcases lt_or_ge k j with h|h
    · simp [ht k j h]
    · rw [hu k (hj.trans_le h),zero_mul]

include ht hn in
theorem throughOnto1666 : Function.Surjective (through1666 R) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  by_contra h
  obtain ⟨i,hi,hu⟩ := last1666 h
  exact (throughLast1666 R ht hn hi hu).1 (congrFun hz i)

include ht hn in
theorem throughPivots1666 (V : Submodule E (Fin N → E)) :
    pivots (V.map (through1666 R)) = pivots V := by
  ext i
  simp only [pivots,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,hne,hu⟩
    have h : z ≠ 0 := by
      rintro rfl
      exact hne (congrFun (map_zero (through1666 R)) i)
    obtain ⟨k,hk,hmax⟩ := last1666 h
    obtain ⟨h₁,h₂⟩ := throughLast1666 R ht hn hk hmax
    have hki : k = i := by
      rcases lt_trichotomy k i with h|h|h
      · exact (hne (h₂ i h)).elim
      · exact h
      · exact (h₁ (hu k h)).elim
    subst k
    exact ⟨z,hz,hk,hmax⟩
  · rintro ⟨z,hz,hi,hmax⟩
    exact ⟨_,⟨z,hz,rfl⟩,throughLast1666 R ht hn hi hmax⟩

variable {A : Type} (M : Matrix (Fin N) A (𝓞 E))

theorem throughRead1666 (z : Fin N → E) (a : A) :
    read185 M a (through1666 R z) = read185 (R*M) a z := by
  change (∑ j, (∑ i, z i * (R i j : E)) * (M j a : E)) =
    ∑ i, z i * ((R*M) i a : E)
  simp only [Matrix.mul_apply,RingOfIntegers.coe_eq_algebraMap,map_sum,map_mul,
    Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [sum_comm]

include ht hn in
theorem throughMark1666 (mark : A → Prop) :
    (marked185 (R*M) mark).map (through1666 R) = marked185 M mark := by
  unfold marked185
  rw [Submodule.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨v,⟨a,ha,hv⟩,rfl⟩
    exact ⟨a,ha,fun b => (throughRead1666 R M v b).trans (hv b)⟩
  · rintro ⟨a,ha,hz⟩
    obtain ⟨v,rfl⟩ := throughOnto1666 R ht hn z
    exact ⟨v,⟨a,ha,fun b => (throughRead1666 R M v b).symm.trans (hz b)⟩,rfl⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.through1666
#print axioms Erdos366.Skeleton.Neutral.last1666
#print axioms Erdos366.Skeleton.Neutral.throughLast1666
#print axioms Erdos366.Skeleton.Neutral.throughOnto1666
#print axioms Erdos366.Skeleton.Neutral.throughPivots1666
#print axioms Erdos366.Skeleton.Neutral.throughRead1666
#print axioms Erdos366.Skeleton.Neutral.throughMark1666
