import AP76Fragment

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

variable {I J : Sector} {P Q R D : Plane} {x y z w : W.Val G}

/-- Changing the low and high sites simultaneously only needs inequalities
on the exterior and the retained sector, respectively. -/
theorem both_lower (j : J ≤ I) (floor : ∀ t ∈ I, temp t P ≤ temp t Q)
    (inside : ∀ t ∈ J, temp t R ≤ temp t D) :
    (Probe.mask J P R : Probe T I G) ≤ Probe.mask J Q D := by
  apply Probe.le_of_res j
  · rw [Probe.res_mask _ _ j,Probe.res_mask _ _ j]
    exact Probe.tap_mono inside
  · intro K k h
    rw [Probe.res_mask_apart _ _ j k h,Probe.res_mask_apart _ _ j k h]
    exact Probe.tap_mono fun t ht => floor t (k ht)

/-- Join the two errors and compare with any target at the requested height.
The target can use its own, possibly negative, exterior floor. -/
theorem transmit {A B a : ℝ} (j : J ≤ I) (tz : W.Typed J z) (tw : W.Typed J w)
    (e₁ : W.Has (Probe.mask J 0 (up A) : Probe T I G) (x-y))
    (e₂ : W.Has (Probe.mask J 0 (up B) : Probe T I G) (y-z))
    (frag : W.Has (Probe.mask J (up a) (up (min A B)) : Probe T I G) (x-w)) :
    W.At (up (min A B)) (z-w) := by
  have a₁ : ∀ t ∈ I, temp t (up (min a 0)) ≤ temp t 0 := by
    intro t _
    simpa only [temp_up,temp_zero] using min_le_right a 0
  have a₂ : ∀ t ∈ I, temp t (up (min a 0)) ≤ temp t (up a) := by
    intro t _
    simpa only [temp_up] using min_le_left a 0
  have l : ∀ t ∈ J, temp t (up (min A B)) ≤ temp t (up A) := by
    intro t _
    simpa only [temp_up] using min_le_left A B
  have r : ∀ t ∈ J, temp t (up (min A B)) ≤ temp t (up B) := by
    intro t _
    simpa only [temp_up] using min_le_right A B
  have m := (e₁.mono (both_lower j a₁ l)).add (e₂.mono (both_lower j a₁ r))
  rw [sub_add_sub_cancel] at m
  exact agree j tz tw m (frag.mono (both_lower j a₂ (fun _ _ => le_rfl)))

end
end Erdos366.Nested
