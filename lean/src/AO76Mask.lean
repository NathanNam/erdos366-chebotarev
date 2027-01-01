import AO76Exact
import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws

namespace Erdos366.Splice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open scoped Classical

open OAI.NumberTheory.Beal.ProbeCalculus
open Filter
variable {α : Type} {u : Ultrafilter α} {L : Series u} {W : World L}
  {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
  {I J K : Sector} {p : Plane} {H : ℝ}

theorem two_sites (h : J ≤ I) (hp : ∀ a ∈ J, H ≤ temp a p) :
    (Probe.mask J 0 (up H) : Probe L I G) ≤ Probe.tap 0 ⊔ Probe.tap p := by
  apply Probe.le_of_res h
  · rw [Probe.res_mask _ _ h,Probe.res_sup _ _ h,Probe.res_tap _ h,Probe.res_tap _ h]
    exact le_sup_of_le_right (Probe.tap_mono (by simpa using hp))
  · intro T ht ha
    rw [Probe.res_mask_apart _ _ h ht ha,Probe.res_sup _ _ ht,Probe.res_tap _ ht]
    exact le_sup_left

theorem mask_pair (h : J ≤ I) (hp : ∀ a ∈ J, H ≤ temp a p) (hH : 0 ≤ H)
    {v c : W.Val G} (vt : W.Typed I v) (vz : W.At 0 v) (vp : W.At p v)
    (ct : W.Typed I c) (ch : W.At (up H) c) :
    W.Has (Probe.mask J 0 (up H) : Probe L I G) (v+c) := by
  have hv : W.Has (Probe.tap 0 ⊔ Probe.tap p : Probe L I G) v :=
    World.has_sup.mpr ⟨World.has_tap.mpr ⟨vt,vz⟩,World.has_tap.mpr ⟨vt,vp⟩⟩
  have hc : W.Has (Probe.tap (up H) : Probe L I G) c := World.has_tap.mpr ⟨ct,ch⟩
  exact (hv.mono (two_sites h hp)).add
    (hc.mono (Probe.mask_le_tap h (by intro s _; simpa using hH)))

end
end Erdos366.Splice
