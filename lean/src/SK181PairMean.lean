import G59Realize
import OAI.NumberTheory.Beal.Gauss.Box
import OAI.NumberTheory.Beal.Mean.Solve

namespace Erdos366.Skeleton.Neutral
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Prices.Laws
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

/-- A section of a compact box of lifts need not be measurable. Preserve
every integrable reading of that section with a single regular mean. -/
theorem pairMean181 {Q : Type*} [MeasurableSpace Q] (μ : Measure Q) [IsFiniteMeasure μ]
    (hm : 0 < μ.real Set.univ)
    {Y : Type} [TopologicalSpace Y] [CompactSpace Y] (s : Q → Y) :
    ∃ m : Mean Y, m.Regular ∧ ∀ f : Y → ℝ, Continuous f → Integrable (fun q => f (s q)) μ →
      m f = (∫ q, f (s q) ∂μ) / μ.real Set.univ := by
  let S := {f : Y → ℝ | Continuous f ∧ Integrable (fun q => f (s q)) μ ∧ 0 ≤ ∫ q, f (s q) ∂μ}
  have hz : 0 ∈ S := ⟨continuous_const, integrable_zero _ _ _, by simp⟩
  have ha : ∀ f ∈ S, ∀ g ∈ S, ∃ h ∈ S, ∀ x, h x ≤ f x + g x := by
    intro f hf g hg
    refine ⟨f + g,⟨hf.1.add hg.1,hf.2.1.add hg.2.1,?_⟩,fun _ => le_rfl⟩
    simp only [Pi.add_apply]
    rw [integral_add hf.2.1 hg.2.1]
    exact add_nonneg hf.2.2 hg.2.2
  have hw : ∀ f ∈ S, ∀ ε : ℝ, 0 < ε → ∃ y, 0 ≤ f y + ε := by
    intro f hf ε hε
    by_contra! bad
    have h : ∫ q, f (s q) ∂μ ≤ ∫ _ : Q, -ε ∂μ :=
      integral_mono_ae hf.2.1 (integrable_const _)
        (Eventually.of_forall fun q => (lt_neg_iff_add_neg.mpr (bad (s q))).le)
    rw [integral_const, smul_eq_mul] at h
    exact (mul_neg_of_pos_of_neg hm (neg_lt_zero.mpr hε)).not_ge (hf.2.2.trans h)
  obtain ⟨m,h⟩ := Mean.solve S hz ha hw (fun _ hf => Mean.bdd_of_continuous hf.1)
  obtain ⟨n,hr,he⟩ := m.exists_regular
  refine ⟨n,hr,fun f hc hi => (he f hc).trans ?_⟩
  let c := (∫ q, f (s q) ∂μ) / μ.real Set.univ
  have hc' : (∫ q, f (s q) ∂μ) = μ.real Set.univ * c :=
    (mul_div_cancel₀ _ hm.ne').symm
  have h₁ : (fun _ => c) - f ∈ S := by
    refine ⟨continuous_const.sub hc,(integrable_const c).sub hi,?_⟩
    simp only [Pi.sub_apply]
    rw [integral_sub (integrable_const c) hi, integral_const, smul_eq_mul,hc',sub_self]
  have h₂ : f - (fun _ => c) ∈ S := by
    refine ⟨hc.sub continuous_const,hi.sub (integrable_const c),?_⟩
    simp only [Pi.sub_apply]
    rw [integral_sub hi (integrable_const c), integral_const,smul_eq_mul,hc',sub_self]
  exact le_antisymm (by simpa only [map_sub,m.const,sub_nonneg] using h _ h₁)
    (by simpa only [map_sub,m.const,sub_nonneg] using h _ h₂)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pairMean181
