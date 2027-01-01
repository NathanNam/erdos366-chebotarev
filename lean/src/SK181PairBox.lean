import SK181PairMean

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
local notation "Qbar" => AlgebraicClosure ℚ
variable {K B : Type} [Field K] [NumberField K] [Field B]
  {a : Arena Qbar B} {H : ColdPrice Qbar} {ρ : PrimeLaws H} {t : ℝ}
  {i : K →+* Qbar} {u : FinPlace ℚ}

/-- A regular conditional realization of the price readings used in
the two-state comparison. The law is given in advance. Its sections
are only auxiliary witnesses and need no measurability assumption. -/
structure PairBox181 (a : Arena Qbar B) (H : ColdPrice Qbar)
    (ρ : PrimeLaws H) (i : K →+* Qbar) (u : FinPlace ℚ) (z : PPlace K u.resPrime.val)
    {t : ℝ} (ht : 0 < t) where
  box : Gauss.Box H a
  base (s : box.Ω) (x : K) : (box.lab s).av (a.emb (i x)) = z.val.abv x ^ t
  mean : Mean box.Ω
  regular : mean.Regular
  agrees (f : box.Ω → ℝ) (g : LocalPair Qbar u t → ℝ) (hf : Continuous f)
    (hg : Measurable g)
    (he : ∀ (s : box.Ω) (q : LocalPair Qbar u t),
      (∀ x, (box.lab s).av (a.emb x) = q.av x) →
      (∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → Qbar),
        (box.lab s).price.real L (a.emb ∘ T) = q.price.real L T) →
      f s = g q) :
    mean f = (∫ q in Empirical.event i t u {z}, g q ∂(induced (liftLaws ρ) ht u :
      Measure (LocalPair Qbar u t))) / z.val.place.weight

/-- Slice the compact price box at a fixed place. Every raw sample
in the conditioning event still admits a lift. -/
theorem pairSlice181 (ha : Extending a) (H : ColdPrice Qbar)
    (i : K →+* Qbar) (u : FinPlace ℚ) (z : PPlace K u.resPrime.val) (ht : 0 < t) :
    ∃ b : Gauss.Box H a,
      (∀ (s : b.Ω) (x : K), (b.lab s).av (a.emb (i x)) = z.val.abv x ^ t) ∧
      ∀ q ∈ event H i u z, ∃ s : b.Ω,
        let r := changeScale ht (includePair q)
        (∀ x, (b.lab s).av (a.emb x) = r.av x) ∧
        ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → Qbar),
          (b.lab s).price.real L (a.emb ∘ T) = r.price.real L T := by
  obtain ⟨b,hb⟩ := exists_box ha H i z.val t
  let S := {s : b.Ω | ∀ x : K, (b.lab s).av (a.emb (i x)) = z.val.abv x ^ t}
  have hS : CompactSpace S := by
    apply isCompact_iff_compactSpace.mp
    apply IsClosed.isCompact
    simp only [S,Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq (b.continuous_av _) continuous_const
  refine ⟨⟨S,b.lab ∘ Subtype.val,fun s => b.good s.val,fun s => b.upper s.val,
    fun _ => (b.continuous_av _).comp continuous_subtype_val,
    fun _ _ => (b.continuous_price _ _).comp continuous_subtype_val⟩,fun s => s.property,?_⟩
  intro q hq
  let w : H.Sample i t z.val :=
    ⟨(rescale q ht).av,(rescale q ht).price,
      fun x => (rescale_av q ht _).trans (congrArg (· ^ t) (hq x)), (rescale q ht).upper⟩
  obtain ⟨s,hav,hp⟩ := hb t ht le_rfl w
  refine ⟨⟨s,fun x => (hav _).trans (w.av_map x)⟩,?_,?_⟩
  · intro x
    exact (hav x).trans ((rescale_av q ht x).trans
      ((changeScale ht (includePair q)).powered x).symm)
  · intro X _ L T
    exact (hp L T).trans ((rescale_real q ht L T).trans
      (changeScale_real (includePair q) ht L T).symm)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.PairBox181
#print axioms Erdos366.Skeleton.Neutral.pairSlice181
