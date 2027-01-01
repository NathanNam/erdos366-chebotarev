import T5Finite

namespace Erdos366.Prices.Tap
open Erdos366.Prices.Body Erdos366.Prices.Cone Erdos366.Prices.Mixing
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {K X D : Type} [Field K] {v : AbsoluteValue K ℝ}

variable [Fintype D]

/-- Pull back a label through each finite box, compare the actual prices
there, then pass to the bounded supremum. No uniform choice of a label
outside the supports or nonvanishing of the first cuts is needed. -/
theorem ordinary_bounds [Nonempty D] (hv : IsNonarchimedean v)
    (P : Functional circleWidth v) {C : Cuts X} (hc : C.Mass)
    {F : X → K} (hF : C.Decay v F) (f : X → D) {A : Finset Plane}
    (ha : A.Nonempty) (hr : Readable C.full F f A) (B : Finset Plane) :
    ordinary P C F ≤ value P C F f B ∧
    value P C F f B ≤ ordinary P C F +
      ↑((circleWidth (A ∪ B) - circleWidth A) * Real.log (Nat.card D)) := by
  let p := P.toPrice hv circleWidth_nonneg circleWidth_singleton
  let E := C.prod (finiteCut (sites B D))
  have hT := E.bounded_of_decay p (hc.prod (finite_mass _)) (copies_decay hF f B)
  have hbase := C.bounded_of_decay p hc hF
  have he (n) : E.slice p (copies F f B) n =
      many P (C.lay n) (F ∘ C.inc n) (f ∘ C.inc n) B := rfl
  constructor
  · refine C.value_le p (Eventually.of_forall fun n => ?_)
    refine le_trans ?_ (E.slice_le p hT n)
    rw [he]
    exact many_ge hv P (C.lay n) (F ∘ C.inc n) (f ∘ C.inc n) B
  · refine E.value_le p (Eventually.of_forall fun n => ?_)
    rw [he]
    exact (many_le hv P _ _ _ ha (readable_cut hr n) B).trans
      (add_le_add (C.slice_le p hbase n) le_rfl)

theorem increment [Nonempty D] (hv : IsNonarchimedean v)
    (P : Functional circleWidth v) {C : Cuts X} (hc : C.Mass)
    {F : X → K} (hF : C.Decay v F) (hn : F ≠ 0) (f : X → D) {A : Finset Plane}
    (ha : A.Nonempty) (hr : Readable C.full F f A) (B : Finset Plane) :
    ∃ r s : ℝ, ↑r = ordinary P C F ∧ ↑s = value P C F f B ∧
      0 ≤ s-r ∧ s-r ≤ (circleWidth (A ∪ B) - circleWidth A) * Real.log (Fintype.card D) := by
  obtain ⟨r,hr'⟩ := finite_of_nonzero hv P hc hF hn
  obtain ⟨s,hs⟩ := finite_of_nonzero hv P (hc.prod (finite_mass _)) (copies_decay hF f B)
    (copies_ne hn f B)
  change (↑s : WithBot ℝ) = value P C F f B at hs
  obtain ⟨hl,hu⟩ := ordinary_bounds hv P hc hF f ha hr B
  rw [← hr', ← hs, WithBot.coe_le_coe] at hl
  rw [← hr', ← hs, ← WithBot.coe_add, WithBot.coe_le_coe, Nat.card_eq_fintype_card] at hu
  exact ⟨r,s,hr',hs,sub_nonneg.mpr hl,sub_le_iff_le_add'.mpr hu⟩

end
end Erdos366.Prices.Tap
