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

/-- The closed upper-level counts determine every multiplicity, hence the sum.
Only thresholds at or below the given common bound are compared. -/
theorem sumLevels179 (H : ℝ) (w u : Fin N → ℝ)
    (hw : ∀ i, w i ≤ H) (hu : ∀ i, u i ≤ H)
    (he : ∀ t : ℝ, t ≤ H →
      (univ.filter (fun i => t ≤ w i)).card = (univ.filter (fun i => t ≤ u i)).card) :
    (∑ i, w i) = ∑ i, u i := by
  let s := univ.image w ∪ univ.image u
  have mw : ∀ i, w i ∈ s := fun i => mem_union_left _ (mem_image_of_mem _ (mem_univ i))
  have mu : ∀ i, u i ∈ s := fun i => mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  have sb : ∀ t ∈ s, t ≤ H := by
    intro t ht
    rcases mem_union.mp ht with h | h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact hw i
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact hu i
  have strict (t : ℝ) :
      (univ.filter (fun i => t < w i)).card = (univ.filter (fun i => t < u i)).card := by
    let r := s.filter (fun z => t < z)
    by_cases h : r.Nonempty
    · let y := r.min' h
      have hy := mem_filter.mp (r.min'_mem h)
      have eq (f : Fin N → ℝ) (hf : ∀ i, f i ∈ s) :
          univ.filter (fun i => t < f i) = univ.filter (fun i => y ≤ f i) := by
        ext i
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun hi => r.min'_le _ (mem_filter.mpr ⟨hf i, hi⟩), fun hi => hy.2.trans_le hi⟩
      rw [eq w mw, eq u mu]
      exact he y (sb y hy.1)
    · have eq (f : Fin N → ℝ) (hf : ∀ i, f i ∈ s) :
          univ.filter (fun i => t < f i) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        exact h ⟨f i, mem_filter.mpr ⟨hf i, (mem_filter.mp hi).2⟩⟩
      rw [eq w mw, eq u mu]
  have split (t : ℝ) (f : Fin N → ℝ) :
      (univ.filter (fun i => f i = t)).card + (univ.filter (fun i => t < f i)).card =
        (univ.filter (fun i => t ≤ f i)).card := by
    rw [← card_union_of_disjoint]
    · congr 1
      ext i
      simp only [mem_union, mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.elim (fun a => a.ge) (fun a => a.le),
        fun h => h.eq_or_lt.imp Eq.symm id⟩
    · rw [disjoint_left]
      intro i hi hj
      exact (mem_filter.mp hj).2.ne' (mem_filter.mp hi).2
  have equal (t : ℝ) (ht : t ∈ s) :
      (univ.filter (fun i => w i = t)).card = (univ.filter (fun i => u i = t)).card := by
    apply Nat.add_right_cancel (m := (univ.filter (fun i => t < w i)).card)
    rw [split t w, strict t, split t u, he t (sb t ht)]
  have total (f : Fin N → ℝ) (hf : ∀ i, f i ∈ s) :
      (∑ t ∈ s, ((univ.filter (fun i => f i = t)).card : ℝ) * t) = ∑ i, f i := by
    simp_rw [← nsmul_eq_mul, ← sum_const, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp [hf i]
  rw [← total w mw, ← total u mu]
  exact sum_congr rfl fun t ht => by rw [equal t ht]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sumLevels179
