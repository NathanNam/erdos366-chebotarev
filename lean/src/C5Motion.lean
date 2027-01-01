import B3Statement

namespace Erdos366.Prices.Cone
open Erdos366.Prices.Body OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {K I X : Type} [Field K] {v : AbsoluteValue K ℝ}

/-- Each truncation has one labelled realization for all placements.
Taking the bounded supremum preserves joint convexity and translation
invariance. A zero truncation contributes bottom even if the other prices
are negative, so default values are used only after taking the supremum. -/
theorem ordinary_motion (hv : IsNonarchimedean v) (p : Functional circleWidth v)
    (C : (I → Plane) → Cuts X) (T : X → K) (hn : T ≠ 0)
    (hm : ∀ z, (C z).Mass) (hd : ∀ z, (C z).Decay v T)
    (hs : ∀ n : ℕ, ∃ (Y : Type) (_ : Finite Y) (L : Layout I Y) (U : Y → K),
      ∀ z, (C z).slice (p.toPrice hv circleWidth_nonneg circleWidth_singleton) T n =
        p.val (L.map z) U) :
    ConvexOn ℝ Set.univ (fun z => (ordinary p (C z) T).unbotD 0) ∧
    ∀ (z : I → Plane) (u : Plane),
      ordinary p (C (fun i => z i + u)) T = ordinary p (C z) T := by
  let q := p.toPrice hv circleWidth_nonneg circleWidth_singleton
  have hb (z) := (C z).bounded_of_decay q (hm z) (hd z)
  have price (z) : (↑((ordinary p (C z) T).unbotD 0) : WithBot ℝ) = (C z).value q T := by
    change (↑(((C z).value q T).unbotD 0) : WithBot ℝ) = _
    obtain ⟨r, hr⟩ := (C z).real_value q (hb z) hn
    rw [← hr, WithBot.unbotD_coe]
  refine ⟨⟨convex_univ, ?_⟩, ?_⟩
  · intro z _ w _ a b ha hb' hab
    apply WithBot.coe_le_coe.mp
    rw [price]
    refine (C _).value_le q (Eventually.of_forall fun n => ?_)
    obtain ⟨Y, _, L, U, hu⟩ := hs n
    rw [hu]
    by_cases h : U = 0
    · rw [p.zero.mpr h]
      exact bot_le
    have bound (x : I → Plane) : amount p L U h x ≤ (ordinary p (C x) T).unbotD 0 := by
      apply WithBot.coe_le_coe.mp
      rw [amount_spec, price, ← hu]
      exact (C x).slice_le q (hb x) n
    rw [← amount_spec p L U h]
    apply WithBot.coe_le_coe.mpr
    refine ((on_layout hv p L U h).1.2 (Set.mem_univ z) (Set.mem_univ w) ha hb' hab).trans ?_
    exact add_le_add (smul_le_smul_of_nonneg_left (bound z) ha)
      (smul_le_smul_of_nonneg_left (bound w) hb')
  · intro z u
    change (C (fun i => z i + u)).value q T = (C z).value q T
    unfold Cuts.value
    congr 2
    funext n
    obtain ⟨Y, _, L, U, hu⟩ := hs n
    rw [hu, hu]
    have he := translate_val hv p (L.map z) U u
    rw [← Layout.map_comp] at he
    exact he

#print axioms ordinary_motion

end
end Erdos366.Prices.Cone
