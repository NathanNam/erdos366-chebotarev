import ProgBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {M j B A : ℕ}

theorem prefix_bound (hj : 0 < j) (hjM : j < M) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    k < ⌊t/M + (1 - (j:ℝ)/M)⌋₊ ↔ j + M*k ≤ ⌊t⌋₊ := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hj.trans hjM
  have hp : 0 ≤ t/M + (1 - (j:ℝ)/M) :=
    add_nonneg (by positivity) (sub_nonneg.mpr ((div_le_one hm).mpr (by exact_mod_cast hjM.le)))
  rw [← Nat.succ_le_iff,Nat.le_floor_iff hp,Nat.le_floor_iff ht]
  push_cast
  constructor <;> intro h <;> field_simp at * <;> linarith

theorem prefix_image (hj : 0 < j) (hjM : j < M) {t : ℝ} (ht : 0 ≤ t) :
    segment M j 0 ⌊t⌋₊ =
      (range ⌊t/M + (1 - (j:ℝ)/M)⌋₊).image (fun k => j+M*k) := by
  ext n
  rw [segment,mem_filter,mem_Ioc,mem_image]
  constructor
  · rintro ⟨⟨_,hna⟩,hnj⟩
    have he : j + M * (n / M) = n := hnj ▸ Nat.mod_add_div n M
    refine ⟨n/M,mem_range.mpr ((prefix_bound hj hjM ht _).mpr ?_),he⟩
    rwa [he]
  · rintro ⟨k,hk,rfl⟩
    exact ⟨⟨by omega, (prefix_bound hj hjM ht k).mp (mem_range.mp hk)⟩,
      by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hjM]⟩

theorem prefix_tally (hj : 0 < j) (hjM : j < M) {t : ℝ} (ht : 0 ≤ t) :
    tally M j 0 ⌊t⌋₊ = (⌊t/M + (1 - (j:ℝ)/M)⌋:ℤ) := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hj.trans hjM
  have hp : 0 ≤ t/M + (1 - (j:ℝ)/M) :=
    add_nonneg (by positivity) (sub_nonneg.mpr ((div_le_one hm).mpr (by exact_mod_cast hjM.le)))
  have hi : Function.Injective (fun k => j + M*k) := by
    intro a b h
    exact Nat.eq_of_mul_eq_mul_left (hj.trans hjM) (Nat.add_left_cancel h)
  rw [tally,prefix_image hj hjM ht,card_image_of_injective _ hi,card_range,
    natCast_floor_eq_intCast_floor hp]

theorem tally_difference (h : B ≤ A) :
    tally M j B A = tally M j 0 A - tally M j 0 B := by
  have hd : Disjoint (segment M j 0 B) (segment M j B A) := by
    apply disjoint_left.mpr
    intro k hk hl
    exact (mem_Ioc.mp (mem_filter.mp hl).1).1.not_ge (mem_Ioc.mp (mem_filter.mp hk).1).2
  have hu : segment M j 0 A = segment M j 0 B ∪ segment M j B A := by
    unfold segment
    rw [← filter_union,Ioc_union_Ioc_eq_Ioc (Nat.zero_le B) h]
  rw [tally,tally,tally,hu,card_union_of_disjoint hd,Nat.cast_add,add_sub_cancel_left]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms prefix_bound
#print axioms prefix_image
#print axioms prefix_tally
#print axioms tally_difference
