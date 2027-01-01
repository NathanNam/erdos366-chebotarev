import AQ76End
import OAI.NumberTheory.Beal.ProbeCalculus.ProbeMasks

namespace Erdos366.QuotientTerm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open scoped Classical
open Filter

variable {α : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
    {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
variable {I B C J K : Sector} {a b : Plane} {x y z : W.Val G} {h : ℝ}

attribute [local instance] OAI.NumberTheory.Beal.Cone.costs in
/-- Keep the outside tap fixed and leave the probe on the inside arbitrary. -/
theorem focus_fragment (j : J ≤ I) (hx : W.Has (Probe.tap a : Probe T I G) x)
    (P : Probe T J G) :
    ∃ y, W.Has (Probe.tap a : Probe T J G) y ∧ W.Has (P.focus I a) (x-y) := by
  let Q : Internal.Probe T I G := P.focus I a
  let D : Internal.Probe T J G := Probe.tap a
  have le : D.patch Q ≤ (Internal.Probe.tap a : Internal.Probe T I G) := by
    apply Internal.Probe.le_of_res j
    · rw [Internal.Probe.res_patch _ _ j, Internal.Probe.res_tap _ j]
      exact inf_le_left
    · intro K k hk
      refine (Internal.Probe.res_mono k (Internal.Probe.patch_le D Q j)).trans ?_
      change (P.focus I a).res K ≤ (Probe.tap a : Probe T I G).res K
      rw [Probe.res_focus_apart P a j k hk,Probe.res_tap _ k]
  exact (Internal.World.has_patch (W := W) (P := D) (Q := Q) (x := x) j).mp
    (World.Has.mono hx (show (D.patch Q : Probe T I G) ≤ Probe.tap a from le))

end
end Erdos366.QuotientTerm
