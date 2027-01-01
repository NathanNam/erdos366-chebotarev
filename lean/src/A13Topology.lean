import A13Compact
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Tensor

namespace Erdos366.Prices.Laws
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {K A : Type} [Field K] [NumberField K] [Field A]
    {H : ColdPrice A} {i : K →+* A} {t : ℝ} {v : FinPlace K}

open Schanuel.TensorPrice

/-- Pointwise topology for local samples. All scalar entries and all
real tensor prices, including the default zero on a zero tensor. -/
def sampleView (p : H.Sample i t v) : (A → ℝ) × (Raw A Plane → ℝ) :=
  (fun x => p.av x, fun T => p.price.real T.lay T.val)

instance sampleTopology : TopologicalSpace (H.Sample i t v) :=
  .induced sampleView inferInstance

theorem sample_embedding :
    IsEmbedding (sampleView (H := H) (i := i) (t := t) (v := v)) := by
  refine ⟨⟨rfl⟩, ?_⟩
  rintro ⟨av,p,_,_⟩ ⟨bv,q,_,_⟩ h
  have he : av = bv := AbsoluteValue.ext fun x => congrFun (congrArg Prod.fst h) x
  subst bv
  have hp : ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → A),
      p.val L T = q.val L T := by
    intro X _ L T
    rcases eq_or_ne T 0 with rfl | ht
    · rw [p.val_zero, q.val_zero]
    rw [p.val_eq_real L ht, q.val_eq_real L ht]
    exact congrArg (fun x : ℝ => (x : WithBot ℝ))
      (congrFun (congrArg Prod.snd h) (.of L T))
  have heq : p = q := by
    rcases p with ⟨⟨f,_⟩,_⟩
    rcases q with ⟨⟨g,_⟩,_⟩
    have he' : @f = @g := by
      funext X _ L T
      exact hp L T
    cases he'
    rfl
  subst q
  rfl

instance sampleT2 : T2Space (H.Sample i t v) :=
  sample_embedding.t2Space

theorem continuous_sample_av (x : A) :
    Continuous (fun p : H.Sample i t v => p.av x) :=
  (continuous_apply x).comp sample_embedding.continuous.fst

theorem continuous_sample_real {X : Type} [Finite X] (L : Layout Plane X) (T : X → A) :
    Continuous (fun p : H.Sample i t v => p.price.real L T) :=
  (continuous_apply (Raw.of L T)).comp sample_embedding.continuous.snd

theorem sample_tendsto {J : Type*} {l : Filter J} {p : J → H.Sample i t v}
    {q : H.Sample i t v}
    (ha : ∀ x : A, Tendsto (fun j => (p j).av x) l (𝓝 (q.av x)))
    (hr : ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → A),
      Tendsto (fun j => (p j).price.real L T) l (𝓝 (q.price.real L T))) :
    Tendsto p l (𝓝 q) := by
  apply sample_embedding.tendsto_nhds_iff.mpr
  exact (tendsto_pi_nhds.mpr ha).prodMk_nhds
    (tendsto_pi_nhds.mpr fun T : Raw A Plane => hr T.lay T.val)

instance sampleCompact [CharZero A] [Algebra.IsAlgebraic ℚ A] :
    CompactSpace (H.Sample i t v) := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.mpr ?_⟩
  intro u _
  obtain ⟨q,ha,hr⟩ := sample_limit_full u id
  refine ⟨q,Set.mem_univ _, ?_⟩
  change Tendsto id u (𝓝 q)
  exact sample_tendsto (fun x => tendsto_nhds_of_eventually_eq (ha x)) hr

end
end Erdos366.Prices.Laws
