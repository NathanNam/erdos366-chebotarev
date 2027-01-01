import C64Orbit

namespace Erdos366.Columns
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Profile MeasureTheory
variable {q : ℝ} {s : Set ℝ}

theorem pm (hs : IsBand s) (q : ℝ) (i : ℤ) : MeasurableSet (piece q s i) :=
  measurableSet_Ico.inter (hs.measurable.preimage (measurable_const.mul measurable_id'))

theorem projected (hs : IsBand s) (hq : 1 < q) (hi : SimpleBand q s) :
    logHaar (⋃ i : ℤ, piece q s i) = logHaar s := by
  have h : ∀ i, MeasurableSet (slice q s i) := fun _ =>
    hs.measurable.inter (measurableSet_Ico.preimage (measurable_const.mul measurable_id'))
  rw [measure_iUnion₀ (piece_distinct hi) (fun i => (pm hs q i).nullMeasurableSet)]
  simp_rw [piece_mass s hq]
  rw [← measure_iUnion (slice_distinct hs hq) h,entire hs hq]

theorem complete_band (hs : IsBand s) (hq : 1 < q) (hi : SimpleBand q s) :
    Inside q s := by
  let U := ⋃ i : ℤ, piece q s i
  let G := Ico 1 q \ U
  have hm : MeasurableSet G := measurableSet_Ico.diff (MeasurableSet.iUnion (pm hs q))
  have hG : IsBand G := (isBand_Ico zero_lt_one _).subset sdiff_subset hm
  refine ⟨s ∪ G,subset_union_left,hs.union hG,?_,?_⟩
  · intro r hr
    obtain ⟨i,hi'⟩ := covers_Ico hq zero_lt_one r hr
    rw [mul_one] at hi'
    by_cases h : q^i*r ∈ U
    · obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact ⟨j+i,Or.inl (by rw [zpow_add₀ (zero_lt_one.trans hq).ne',mul_assoc]; exact hj.2)⟩
    exact ⟨i,Or.inr ⟨hi',h⟩⟩
  have hd : Disjoint s G := disjoint_left.mpr fun r hr hg =>
    hg.2 (mem_iUnion.mpr ⟨0,hg.1,by simpa using hr⟩)
  have hd' : Disjoint U G := disjoint_left.mpr fun _ hr hg => hg.2 hr
  have he : U ∪ G = Ico 1 q := by
    have : U ⊆ Ico 1 q := iUnion_subset fun _ => inter_subset_left
    exact union_sdiff_cancel this
  have hm' : logHaar (s ∪ G) = logHaar (Ico 1 q) := by
    rw [measure_union hd hm,← projected hs hq hi,← measure_union hd' hm,he]
  rw [Measure.real,hm']
  simpa [Measure.real] using logHaar_real_Ico zero_lt_one hq.le

end
end Erdos366.Columns
