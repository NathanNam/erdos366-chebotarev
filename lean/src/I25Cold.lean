import I25Data
import I25Vanishing
import I25Limit

namespace Erdos366.Prices.Interp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {A B ν X : Type} [Field A] [Field B] [Finite ν] [Finite X]
variable {a : Arena A B} {p : PriceAt B} {v : AbsoluteValue A ℝ}

open Erdos366.Prices.Laws MeasureTheory

/-- Return to the library's width without changing any value. -/
def planar (G : Functional circleWidth v) (hu : IsNonarchimedean v) : PlanePrice v where
  toFlexPrice := (G.toPrice hu circleWidth_nonneg circleWidth_singleton).toFlexPrice
  width_nonneg s _ := by rw [← circleWidth_eq_flat]; exact circleWidth_nonneg s
  width_singleton z := by rw [← circleWidth_eq_flat]; exact circleWidth_singleton z
  direct := by
    intro X I _ _ s L T hs hL hT
    rw [← circleWidth_eq_flat]
    exact G.direct hs hL hT

variable [CharZero A] {u : FinPlace ℚ}

theorem abs_zero_limit (q : LocalPair A u 1) (x : A) :
    Tendsto (fun n => (changeScale (step_pos n) q).av x) atTop (𝓝 (trivAV A x)) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [trivAV_eq_one hx]
  have h := (Real.continuousAt_const_rpow (q.av.pos hx).ne').tendsto.comp step_zero
  rw [Real.rpow_zero] at h
  exact h

variable [Algebra.IsAlgebraic ℚ A]

theorem step_limit {G : Functional circleWidth (trivAV A)} {ρ : PairLaws A}
    (h : FirstOrder G ρ) (u : FinPlace ℚ) (L : Layout Plane X) (T : X → A) :
    ∀ᵐ q ∂(ρ u : Measure (LocalPair A u 1)),
      Tendsto (fun n => (changeScale (step_pos n) q).price.real L T)
        atTop (𝓝 ((G.val L T).unbotD 0)) := by
  filter_upwards [vanishing h u L T] with q hq
  have ht : Tendsto stepSize atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨step_zero,Eventually.of_forall step_pos⟩
  exact (hq.comp ht).congr fun n => (changeScale_real q (step_pos n) L T).symm

/-- Extend the actual geometric functional of Prices 1.3. A single
ultrafilter refines the iterated filter "almost every pair, then small
scale". This never intersects uncountably many full-measure events. -/
theorem lift_cold [IsAlgClosed A] {G : Functional circleWidth (trivAV A)}
    {ρ : PairLaws A} (h : FirstOrder G ρ) (u : FinPlace ℚ) :
    Nonempty (Lifted (planar G (trivAV_ultra A))) := by
  obtain ⟨B,_,_,a,he⟩ := exists_extending A
  obtain ⟨f,hf⟩ := local_bound (A := A) u
  obtain ⟨g,hg⟩ := he f
  let I := LocalPair A u 1 × ℕ
  let Q (i : I) := changeScale (step_pos i.2) i.1
  have ht (n : ℕ) : stepSize n ≤ 1 := by
    exact (step_anti (Nat.zero_le n)).trans (by simp [stepSize])
  choose p hp hb hav heq using fun i : I => hg (Q i).av (Q i).price
    (hf (step_pos i.2) (ht i.2) (Q i)) (local_dense (step_pos i.2) (Q i))
  let l : Filter I := (ae (ρ u : Measure (LocalPair A u 1))).curry atTop
  have hn : l.NeBot := by
    rw [Filter.neBot_iff]
    intro e
    have hfalse : ∀ᶠ _i in l, False := by rw [e]; simp
    obtain ⟨_,ht'⟩ := (eventually_curry_iff.mp hfalse).exists
    exact ht'.exists.choose_spec
  let U := Ultrafilter.of l
  have hbdd (x : B) : ∃ b, ∀ᶠ i in U, (p i).av x ≤ b := ⟨g x,Eventually.of_forall fun i => hb i x⟩
  obtain ⟨q,hq,hv,hQ⟩ := good_limit (a := a) U p hp hbdd
  refine ⟨⟨B,a,q,hq,?_,?_⟩⟩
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

end
end Erdos366.Prices.Interp
