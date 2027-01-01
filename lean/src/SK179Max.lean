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

variable (V : Submodule K (Fin N → K)) (H : ℝ) (h : Fin N → ℝ)

theorem down179 {s t : ℝ} (hst : s ≤ t) :
    forward V H h t ≤ forward V H h s := by
  apply Submodule.span_mono
  rintro x (⟨hx,ht⟩|⟨j,rfl,hj⟩)
  · exact Or.inl ⟨hx,hst.trans ht⟩
  · exact Or.inr ⟨j,rfl,hst.trans hj⟩

/-- Maximize the available weight for one first index. The threshold
may be any real number, including an endpoint of the filtration. -/
theorem best179 (hh : ∀ i, 0 < h i ∧ h i < H) (i : Fin N) :
    ∃ (w : ℝ) (v : Fin N → K), Erdos366.Skeleton.Depths.first v i ∧
      h i ≤ w ∧ w ≤ H ∧ v ∈ forward V H h w ∧
      ∀ t ≤ H, (∃ z ∈ forward V H h t, Erdos366.Skeleton.Depths.first z i) ↔ t ≤ w := by
  let B := insert H (univ.image h)
  let A := B.filter (fun t => ∃ z ∈ forward V H h t, Erdos366.Skeleton.Depths.first z i)
  have hi : h i ∈ A := by
    refine mem_filter.mpr ⟨mem_insert_of_mem (mem_image_of_mem h (mem_univ _)),row K i,
      Submodule.subset_span (Or.inr ⟨i,rfl,le_rfl⟩),?_⟩
    exact ⟨by simp [row],fun j hj => by simp [row,hj.ne']⟩
  let w := A.max' ⟨_,hi⟩
  obtain ⟨hw,v,hv,hf⟩ := mem_filter.mp (show w ∈ A from A.max'_mem _)
  refine ⟨w,v,hf,A.le_max' _ hi,?_,hv,?_⟩
  · rcases mem_insert.mp hw with e | hw'
    · exact e.le
    · obtain ⟨j,_,e⟩ := mem_image.mp hw'
      exact e ▸ (hh j).2.le
  intro t ht
  refine ⟨?_,fun he => ⟨v,down179 V H h he hv,hf⟩⟩
  rintro ⟨z,hz,hzi⟩
  let C := B.filter fun r => t ≤ r
  have hc : C.Nonempty := ⟨H,mem_filter.mpr ⟨mem_insert_self _ _,ht⟩⟩
  let r := C.min' hc
  obtain ⟨hr,hle⟩ := mem_filter.mp (show r ∈ C from C.min'_mem _)
  have htr : forward V H h t ≤ forward V H h r := by
    apply Submodule.span_mono
    rintro x (⟨hx,ht'⟩|⟨j,rfl,hj⟩)
    · exact Or.inl ⟨hx,C.min'_le _ (mem_filter.mpr ⟨mem_insert_self _ _,ht'⟩)⟩
    · exact Or.inr ⟨j,rfl,C.min'_le _
        (mem_filter.mpr ⟨mem_insert_of_mem (mem_image_of_mem h (mem_univ _)),hj⟩)⟩
  exact hle.trans (A.le_max' r (mem_filter.mpr ⟨hr,z,htr hz,hzi⟩))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.down179
#print axioms Erdos366.Skeleton.Neutral.best179
