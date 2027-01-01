import B3Pass

namespace Erdos366.Prices.Body
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {K X Y Z D : Type} [Field K] {v : AbsoluteValue K ℝ}
variable {W : Finset Plane → ℝ} {I : Type}

/-- Ordinary value of the array, taking the supremum of truncations of
the original functional. There is no cone renormalization here. -/
def ordinary (P : Functional circleWidth v) (C : Cuts X) (T : X → K) : WithBot ℝ :=
  sSup (Set.range fun n => P.val (C.lay n) (T ∘ C.inc n))

/-- The two prices in the comparison are genuine bounded suprema, even
when some added factors vanish. A nonzero array has real value. -/
theorem finite_of_nonzero (hv : IsNonarchimedean v) (P : Functional circleWidth v)
    {C : Cuts X} (hc : C.Mass) {T : X → K} (h : C.Decay v T) (hn : T ≠ 0) :
    ∃ r : ℝ, ↑r = ordinary P C T := by
  let p := P.toPrice hv circleWidth_nonneg circleWidth_singleton
  exact C.real_value p (C.bounded_of_decay p hc h) hn

/-- Prices 3.14. One converter for every ordinary functional, extra
format, copy count and restricted family. Taking I to be a subtype of
assignment words and w the inclusion gives the subset assertion. -/
theorem lemma_3_14 [Fintype D] [Nonempty D] (hv : IsNonarchimedean v)
    {C : Cuts X} {E : Cuts Y} (hc : C.Mass) (he : E.Mass)
    {S : D → X → K} {T : D → Y → K} (hs : Terms C v S) (ht : Terms E v T) :
    ∃ M : X × Y → K, M ≠ 0 ∧ (C.prod E).Decay v M ∧
      ∀ (P : Functional circleWidth v),
      (∃ r : ℝ, ↑r = ordinary P (C.prod E) M) ∧
      (∀ {Z : Type} (G : Cuts Z), G.Mass → ∀ (V : D → Z → K), (∀ d, G.Decay v (V d)) →
        ordinary P (E.prod G) (single T V) ≤
          ordinary P (C.prod G) (single S V) + ordinary P (C.prod E) M) ∧
      (∀ (m : ℕ) {I : Type} [Fintype I] (w : I → Fin m → D)
          {Z : Type} (G : Cuts Z), G.Mass → ∀ (V : I → Z → K), (∀ i, G.Decay v (V i)) →
        ordinary P ((E.pow m).prod G) (words w T V) ≤
          ordinary P ((C.pow m).prod G) (words w S V) + m • ordinary P (C.prod E) M) := by
  obtain ⟨M,hn,hd,a,ha⟩ := make_converter hv hs ht
  refine ⟨M,hn,hd,fun P => ⟨finite_of_nonzero hv P (hc.prod he) hd hn, ?_, ?_⟩⟩
  · intro Z G hg V hV
    let p := P.toPrice hv circleWidth_nonneg circleWidth_singleton
    exact single_pass p ha V ((C.prod E).bounded_of_decay p (hc.prod he) hd)
      ((C.prod G).bounded_of_decay p (hc.prod hg) (single_decay hv hs.regular hV))
  · intro m I fi w Z G hg V hV
    let p := P.toPrice hv circleWidth_nonneg circleWidth_singleton
    exact words_pass p w ha V ((C.prod E).bounded_of_decay p (hc.prod he) hd)
      (((C.pow m).prod G).bounded_of_decay p ((hc.pow m).prod hg) (words_decay w hv hs.regular hV))


end
end Erdos366.Prices.Body
