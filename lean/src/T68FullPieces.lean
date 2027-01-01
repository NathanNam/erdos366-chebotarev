import S14BandsCut

namespace Erdos366.Tile
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

open Set Filter MeasureTheory
open OAI.NumberTheory.Beal.Profile
open Erdos366.Columns Erdos366.Sep

variable {q : ℝ} {b c : Set ℝ}

/-- The standard half-open band meets each positive orbit. -/
theorem full_Ico (hq : 1 < q) :
    ∀ᵐ z ∂logHaar, ∃ i : ℤ, q^i*z ∈ Ico 1 q := by
  filter_upwards [logHaar_ae_pos] with z hz
  obtain ⟨i,hi⟩ := exists_mem_Ico_zpow hz hq
  refine ⟨-i,(piece_iff hq i _).mp ?_⟩
  rwa [zpow_neg,mul_inv_cancel_left₀ (zpow_pos (zero_lt_one.trans hq) i).ne']

/-- Count each point of c by the unique scale that places it in b.
Both existence and uniqueness can fail on null sets. -/
theorem full_pieces (hc : MeasurableSet c) (hb : MeasurableSet b) (hi : SimpleBand q b)
    (hu : ∀ᵐ z ∂logHaar, ∃ i : ℤ, q^i*z ∈ b) :
    logHaar c = ∑' i : ℤ, logHaar (c ∩ ((fun z => q^i*z) ⁻¹' b)) := by
  let s := fun i : ℤ => c ∩ ((fun z => q^i*z) ⁻¹' b)
  have he : c =ᵐ[logHaar] ⋃ i, s i := by
    filter_upwards [hu] with z hz
    obtain ⟨i,hz⟩ := hz
    exact propext ⟨fun h => mem_iUnion.mpr ⟨i,h,hz⟩,
      fun h => by obtain ⟨_,w⟩ := mem_iUnion.mp h; exact w.1⟩
  have hd : Pairwise (fun i j => AEDisjoint logHaar (s i) (s j)) := by
    intro i j hij
    have hz : ∀ᵐ z ∂logHaar, z ∉ s i ∩ s j := by
      filter_upwards [hi] with z h
      exact fun w => hij (h i j w.1.2 w.2.2)
    simpa only [AEDisjoint,ae_iff,not_not,ofPred_mem_eq] using hz
  exact (measure_congr he).trans (measure_iUnion₀ hd fun _ =>
    (hc.inter (hb.preimage (measurable_const.mul measurable_id))).nullMeasurableSet)

end
end Erdos366.Tile
