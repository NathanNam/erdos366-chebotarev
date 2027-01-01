import ACEnd
/-! The interface also works in the opposite direction, with unchanged values. -/
namespace Erdos366.Prices
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {K X Y : Type} [Field K] {W : Finset Plane → ℝ} {v : AbsoluteValue K ℝ}

/-- Recover the one-site formulation, including the literal circular width. -/
def fromLibrary (p : PlanePrice v) : Functional circleWidth v where
  val := p.val
  zero := p.val_eq_bot
  reindex L M e he T U h := by
    rw [he,show T = U ∘ e from funext h]
    exact p.val_comap M U e
  scalar c := p.val_const _ c
  tensor := p.val_tmul
  point := by
    intro I J Z _ _ _ _ _ _ a R f hi T U hu
    refine p.val_le_of_pull_contract (Layout.atom a I)
      (fun x => (x.2,x.1.2)) (fun x => f x.2 x.1.1) ?_ ?_ (fun x => hi _ _) ?_
    · intro s x y h
      exact ⟨h.2,h.1.2⟩
    · apply Layout.At.pure (s:=a)
      intro x y h
      dsimp only
      rw [h.2 rfl,h.1.1 rfl]
    · exact fun y => hu y.1 y.2
  blocks := by
    intro X I _ _ _ _ s L T hs hL hb
    obtain ⟨l,hl,ht⟩ := hb
    rw [circleWidth_eq_flat]
    refine p.direct hs hL ?_
    intro a ha i j x y hxy hx hy
    exact (ht _ ha i x hx).symm.trans ((hl _ ha x y hxy).trans (ht _ ha j y hy))

/-- Every value survives the return from the preprint's rules to the library. -/
theorem round_trip (p : PlanePrice v) [Finite X] (L : Layout Plane X) (T : X → K) :
    ((fromLibrary p).toPrice p.ultra circleWidth_nonneg circleWidth_singleton).val L T =
      p.val L T := rfl

theorem translate_val (hv : IsNonarchimedean v) (P : Functional circleWidth v)
    [Finite X] (L : Layout Plane X) (T : X → K) (u : Plane) :
    P.val (L.map (· + u)) T = P.val L T := by
  by_cases hT : T = 0
  · rw [P.zero.mpr hT, P.zero.mpr hT]
  have h := (on_layout hv P L T hT).2 id u
  rw [← amount_spec P L T hT (· + u), show amount P L T hT (· + u) = amount P L T hT id from h,amount_spec,Layout.map_id]

#print axioms fromLibrary

end
end Erdos366.Prices
