import AO76Angle

namespace Erdos366.Splice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open scoped Classical

variable {L : PriceModel} {X V : Type} [Fintype X] [Nonempty X] [Fintype V] [AddCommGroup V]
  {A : Env X} {I J K : Sector} {d : ℝ} {x y z : X → V}

/-- Pay for x and z at one site, and thereby recover y = x-z there.
The direction of the tilt only depends on the two sectors. -/
theorem recover (h : I.Bisect J K) (hd : 0 ≤ d) {ε : ℝ} (he : 0 < ε) :
    ∃ p : Plane, ∀ (b : Body L X), b.Sep → A.Typed I x → A.Typed K z →
      Holds b (tap L (up d) x) → Holds b (tap L 0 z) → (∀ a, y a = x a - z a) →
      (b + tap L p y).cost A ≤ b.cost A +
        (J.dot p * Real.log (Fintype.card V) - price J d (Real.log (Fintype.card V)) + ε) := by
  have hl : 0 ≤ Real.log (Fintype.card V) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ Fintype.card V from Fintype.card_pos))
  obtain ⟨p,hp⟩ := tilt h hd hl he
  refine ⟨p,?_⟩
  intro b hb tx tz hx hz hy
  have h₁ := charge hb tx hx p
  have h₂ := charge (hb.add_right (tap L p x)) tz (hz.right _) p
  have hc : Holds (b + tap L p x + tap L p z) (tap L p y) := by
    apply compute ((holds_tap (f := x)).left b |>.right _) (holds_tap (f := z) |>.left _)
    intro u v ex ez
    rw [hy u,hy v,ex,ez]
  have hi : b + tap L p y ≤ b + tap L p x + tap L p z :=
    (add_le_add (((b.le_add _).trans (Body.le_add _ _))) (le_refl _)).trans hc
  have hc' := cost_mono A (hb.add_right _) ((hb.add_right _).add_right _) hi
  linarith only [h₁,h₂,hp,hc']

end
end Erdos366.Splice
