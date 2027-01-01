import AO76End

namespace Erdos366.Nested
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open scoped Classical
open Filter

variable {α : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
  {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]

variable {I L J : Sector} {a b : Plane} {x y z : W.Val G}

/-- Restrict the hotter region, keeping the exterior floor fixed. -/
theorem shrink (k : J ≤ L) (h : L ≤ I) (hab : ∀ r ∈ L, temp r a ≤ temp r b) :
    (Probe.mask J a b : Probe T I G) ≤ Probe.mask L a b := by
  have e := Probe.focus_mono (L := T) (X := G) (a := a) h (Probe.mask_le_tap k hab)
  unfold Probe.mask at e
  rw [Probe.focus_focus _ _ k h] at e
  exact e

/-- A value of the middle type carries the same mask viewed in the ambient sector. -/
theorem enlarge (k : J ≤ L) (h : L ≤ I)
    (hx : W.Has (Probe.mask J a b : Probe T L G) x) :
    W.Has (Probe.mask J a b : Probe T I G) x := by
  have hr : W.Has ((Probe.mask J a b : Probe T I G).res L) x := by
    unfold Probe.mask
    rw [Probe.res_focus_mid _ _ h k]
    exact hx
  exact ((World.has_res h).mp hr).2

theorem nested (k : J ≤ L) (h : L ≤ I) (hab : ∀ r ∈ L, temp r a ≤ temp r b)
    (hx : W.Has (Probe.mask L a b : Probe T I G) (x-y))
    (hy : W.Has (Probe.mask J a b : Probe T L G) (y-z)) :
    W.Has (Probe.mask J a b : Probe T I G) (x-z) := by
  simpa only [sub_add_sub_cancel] using (hx.mono (shrink k h hab)).add (enlarge k h hy)

end
end Erdos366.Nested
