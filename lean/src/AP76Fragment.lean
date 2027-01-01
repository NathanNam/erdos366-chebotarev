import AP76Mask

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

variable {I J : Sector} {a b : Plane} {x y z : W.Val G}

/-- On a value already of the piece type, the mask is a full tap there. -/
theorem on_piece (h : J ≤ I) (t : W.Typed J x)
    (m : W.Has (Probe.mask J a b : Probe T I G) x) : W.At b x := by
  have h' := (World.has_res (P := (Probe.mask J a b : Probe T I G)) h).mpr ⟨t,m⟩
  rw [Probe.res_mask _ _ h] at h'
  exact (World.has_tap.mp h').2

/-- Any two finite-depth fragments of the same ambient value
are congruent at that depth on their own type. -/
theorem agree (h : J ≤ I) (ty : W.Typed J y) (tz : W.Typed J z)
    (hy : W.Has (Probe.mask J a b : Probe T I G) (x-y))
    (hz : W.Has (Probe.mask J a b : Probe T I G) (x-z)) :
    W.At b (y-z) := by
  apply on_piece (a := a) h (ty.sub tz)
  have eq : (x-z) - (x-y) = y-z := by abel
  rw [← eq]
  exact hz.sub hy

/-- Existence and independence for the actual floor and any nonnegative height. -/
theorem compare (h : J ≤ I) (tx : W.Typed I x) (fx : W.At 0 x)
    (ty : W.Typed J y) (hy : W.Has (Probe.mask J 0 b : Probe T I G) (x-y)) :
    (∃ z : W.Val G, W.Has (Probe.tap 0 : Probe T J G) z ∧
      W.Has (Probe.mask J 0 b : Probe T I G) (x-z)) ∧
    ∀ z : W.Val G, W.Typed J z →
      W.Has (Probe.mask J 0 b : Probe T I G) (x-z) → W.At b (y-z) := by
  exact ⟨World.fragment h (World.has_tap.mpr ⟨tx,fx⟩) b, fun _ tz hz => agree h ty tz hy hz⟩

end
end Erdos366.Nested
