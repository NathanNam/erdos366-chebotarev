import M4Data

/-! An appended tap is finite and has size zero. Thus its truncation
is the tap of the restricted function, with the original decay bound.
Eventual finite comparisons suffice since the cuts cover every index. -/

namespace Erdos366.Prices.Mixing
open Erdos366.Prices.Body Erdos366.Prices.Cone
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {K A D : Type} [Field K] {v : AbsoluteValue K ℝ}

def tapValue (P : Functional circleWidth v) (C : Cuts A) (F : A → K) [Fintype D]
    (f : A → D) (b : Plane) : WithBot ℝ :=
  ordinary P (C.prod (finiteCut (Layout.atom b D))) (record F f)

variable {C : Cuts A} {F : A → K}

theorem cut_at {a : Plane} {f : A → D} (h : C.full.At a f) (n : ℕ) :
    (C.lay n).At a (f ∘ C.inc n) :=
  fun x y hh => h _ _ ((C.rel n a x y).mp hh)

theorem cuts_eventually_ne (C : Cuts A) (hn : F ≠ 0) :
    ∀ᶠ n in atTop, F ∘ C.inc n ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  filter_upwards [C.cover x] with n hx'
  obtain ⟨i,hi⟩ := hx'
  intro h
  apply hx
  simpa only [Function.comp_apply, hi, Pi.zero_apply] using congrFun h i

variable [Fintype D]

theorem record_decay (hF : C.Decay v F) (f : A → D) (b : Plane) :
    (C.prod (finiteCut (Layout.atom b D))).Decay v (record F f) := by
  obtain ⟨e, he, d, hd⟩ := hF
  refine ⟨e, he, d, fun x => ?_⟩
  change v (record F f x) ≤ Real.exp (d - e * (C.size x.1 + 0))
  rw [add_zero, record]
  split
  · exact hd _
  · rw [map_zero]
    exact (Real.exp_pos _).le

theorem tapValue_le_eventually (hv : IsNonarchimedean v) (P : Functional circleWidth v)
    {C : Cuts A} (hc : C.Mass) {F : A → K} (hF : C.Decay v F) (f g : A → D)
    (b : Plane) (h : ∀ᶠ n in atTop, cost P (C.lay n) (F ∘ C.inc n) (f ∘ C.inc n) b ≤
      cost P (C.lay n) (F ∘ C.inc n) (g ∘ C.inc n) b) :
    tapValue P C F f b ≤ tapValue P C F g b := by
  let p := P.toPrice hv circleWidth_nonneg circleWidth_singleton
  let J := C.prod (finiteCut (Layout.atom b D))
  have hg := J.bounded_of_decay p (hc.prod (finite_mass _)) (record_decay hF g b)
  change J.value p (record F f) ≤ J.value p (record F g)
  apply Cuts.value_le
  filter_upwards [h] with n hn
  exact le_trans hn (J.slice_le p hg n)

theorem tapValue_le (hv : IsNonarchimedean v) (P : Functional circleWidth v)
    {C : Cuts A} (hc : C.Mass) {F : A → K} (hF : C.Decay v F) (f g : A → D)
    (b : Plane) (h : ∀ n, cost P (C.lay n) (F ∘ C.inc n) (f ∘ C.inc n) b ≤
      cost P (C.lay n) (F ∘ C.inc n) (g ∘ C.inc n) b) :
    tapValue P C F f b ≤ tapValue P C F g b :=
  tapValue_le_eventually hv P hc hF f g b (Eventually.of_forall h)

theorem tapValue_real (hv : IsNonarchimedean v) (P : Functional circleWidth v)
    {C : Cuts A} (hc : C.Mass) {F : A → K} (hF : C.Decay v F) (hn : F ≠ 0)
    (f : A → D) (b : Plane) :
    (↑((tapValue P C F f b).unbotD 0) : WithBot ℝ) = tapValue P C F f b := by
  obtain ⟨r,hr⟩ := finite_of_nonzero hv P (hc.prod (finite_mass _))
    (record_decay hF f b) (record_ne hn f)
  unfold tapValue
  rw [← hr, WithBot.unbotD_coe]

end
end Erdos366.Prices.Mixing
