import P13Regular

namespace Erdos366.Prices.Laws
open MeasureTheory
noncomputable section
set_option autoImplicit false

/-- A continuous image of a compact conull support is exactly the
support of the induced law, and still has full measure. -/
theorem push_support {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (hμ : (μ : Measure X) ((μ : Measure X).support)ᶜ = 0)
    (g : X → Y) (hg : Continuous g) :
    (μ.map g : Measure Y).support = g '' (μ : Measure X).support ∧
    (μ.map g : Measure Y) ((μ.map g : Measure Y).support)ᶜ = 0 := by
  have hc : IsClosed (g '' (μ : Measure X).support) :=
    (Measure.isClosed_support.isCompact.image hg).isClosed
  have hn : (μ.map g : Measure Y) (g '' (μ : Measure X).support)ᶜ = 0 := by
    rw [μ.map_apply' hg.measurable.aemeasurable hc.isOpen_compl.measurableSet]
    exact measure_mono_null (fun x hx hs => hx ⟨x,hs,rfl⟩) hμ
  have he : (μ.map g : Measure Y).support = g '' (μ : Measure X).support := by
    refine Set.Subset.antisymm (Measure.support_subset_of_isClosed hc hn) ?_
    rintro _ ⟨x,hx,rfl⟩
    rw [Measure.support_eq_forall_isOpen]
    intro U hU ho
    rw [μ.map_apply' hg.measurable.aemeasurable ho.measurableSet]
    exact (Measure.mem_support_iff_forall x).mp hx _ ((ho.preimage hg).mem_nhds hU)
  exact ⟨he,by rw [he]; exact hn⟩

end
end Erdos366.Prices.Laws
