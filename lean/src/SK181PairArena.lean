import SK181PairSelect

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

/-- Keep the ambient extension property in the construction of
I25Cold.lift_cold, so every conditional law uses this very arena. -/
theorem pairArena181 (ha : Extending a)
    (h : FirstOrder (fromLibrary H.toPrice) (liftLaws ρ)) (u : FinPlace ℚ) :
    ∃ p : PriceAt B, Good a p ∧ (∀ x, p.av (a.emb x) = trivAV Qbar x) ∧
      ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → Qbar),
        p.price.real L (a.emb ∘ T) = H.real L T := by
  obtain ⟨f,hf⟩ := local_bound (A := Qbar) u
  obtain ⟨g,hg⟩ := ha f
  let I := LocalPair Qbar u 1 × ℕ
  let Q (i : I) := changeScale (step_pos i.2) i.1
  have ht (n : ℕ) : stepSize n ≤ 1 := by
    exact (step_anti (Nat.zero_le n)).trans (by simp [stepSize])
  choose p hp hb hav heq using fun i : I => hg (Q i).av (Q i).price
    (hf (step_pos i.2) (ht i.2) (Q i)) (local_dense (step_pos i.2) (Q i))
  let l : Filter I := (ae (liftLaws ρ u : Measure (LocalPair Qbar u 1))).curry atTop
  have hn : l.NeBot := by
    rw [Filter.neBot_iff]
    intro e
    have hfalse : ∀ᶠ _i in l, False := by rw [e]; simp
    obtain ⟨_,ht'⟩ := (eventually_curry_iff.mp hfalse).exists
    exact ht'.exists.choose_spec
  let U := Ultrafilter.of l
  have hbdd (x : B) : ∃ b, ∀ᶠ i in U, (p i).av x ≤ b := ⟨g x,Eventually.of_forall fun i => hb i x⟩
  obtain ⟨q,hq,hv,hQ⟩ := good_limit (a := a) U p hp hbdd
  refine ⟨q,hq,?_,?_⟩
  · intro x
    refine tendsto_nhds_unique (hv (a.emb x)) ?_
    refine Tendsto.congr (fun i => (hav i x).symm) ?_
    exact (Tendsto.curry (f := fun r n => (changeScale (step_pos n) r).av x)
      (Eventually.of_forall fun r => abs_zero_limit r x)).mono_left (Ultrafilter.of_le l)
  · intro X _ L T
    refine tendsto_nhds_unique (hQ L (a.emb ∘ T)) ?_
    refine Tendsto.congr (fun i => (heq i L T).symm) ?_
    exact (Tendsto.curry (f := fun r n => (changeScale (step_pos n) r).price.real L T)
      (step_limit h u L T)).mono_left (Ultrafilter.of_le l)

/-- One cold arena and compatible compact conditional boxes for all
fields and positive scales, carrying the laws used in 5.9. -/
structure PairData181 where
  cold : ColdPrice Qbar
  law : PrimeLaws cold
  r : Lifted cold.toPrice
  charZero : CharZero r.field
  marg : Marginals (liftLaws law)
  image : ImageLaws (liftLaws law)
  dom : Laws.Dominates (fromLibrary cold.toPrice) (liftLaws law)
  budget : Budget (fromLibrary cold.toPrice) (liftLaws law)
  warm {K : Type} [Field K] [NumberField K] (i : K →+* Qbar) (u : FinPlace ℚ)
    (z : PPlace K u.resPrime.val) {t : ℝ} (ht : 0 < t) :
      PairBox181 r.arena cold law i u z ht

theorem pairData181 : Nonempty PairData181 := by
  obtain ⟨C,ν,hc,hν⟩ := universal Qbar
  have hm : Marginals (liftLaws ν) := fun {_} _ _ j v w =>
    (lift_mass ν j v w).trans ((hν j).1 v w)
  have hi := image_laws ν hc
  have hd : Laws.Dominates (fromLibrary C.toPrice) (liftLaws ν) := by
    intro v q hq t ht X _ L T hint
    exact lift_dominated ν hc v q hq ht L hint
  have hb : Budget (fromLibrary C.toPrice) (liftLaws ν) := by
    intro T t ht
    refine ⟨gap_integrable ν _ T ht,?_⟩
    obtain ⟨K,_,_,j,U,rfl⟩ := represent T
    rw [funext (expected_eq ν j U ht),height_lift]
    exact (hν j).2 U t ht
  obtain ⟨B,_,hchar,a,he⟩ := exists_extending Qbar
  obtain ⟨p,hp,hv,hL⟩ := pairArena181 he (corollary_2_2 hi hd hb)
    (primeIndex.symm ⟨2,Nat.prime_two⟩)
  exact ⟨⟨C,ν,⟨B,a,p,hp,hv,hL⟩,hchar,hm,hi,hd,hb,fun {_} _ _ j v z {_} ht =>
    (pairSelect181 he hm j v z ht).some⟩⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pairArena181
#print axioms Erdos366.Skeleton.Neutral.PairData181
#print axioms Erdos366.Skeleton.Neutral.pairData181
