import AO76Lift
import AO76Mask

namespace Erdos366.Splice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open scoped Classical

open Erdos366.Carry Erdos366.CarryCut
variable {X ι : Type} {r : ℕ} {I J K : Sector} {P : Plane} {d H s : ℝ}
open OAI.NumberTheory.Beal.ProbeCalculus
open Filter
variable {α : Type} {u : Ultrafilter α} {L : Series u} {W : World L}
  {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]

variable (x : X → ι → ℤ) (w : W.Val (fun _ => X × Fresh ι r))

/-- A tap on the residual cools to P. Adding the discarded residue
at that same site permits the nonlinear lift. -/
theorem lift_at (h : I.Bisect J K) (hd : ∀ a ∈ I, temp a P ≤ d) (hs : 0 ≤ s)
    (tx : W.Typed I (fun i a => old x r (w i a)))
    (ty : W.Typed J (fun i a => witness (w i a)))
    (tz : W.Typed K (fun i a => discarded (w i a)))
    (hr : W.At (up (s*d)) (fun i a => diff (reduce r ∘ x) (w i a)))
    (hz : W.At (s • P) (fun i a => discarded (w i a))) :
    W.At (s • P) (fun i a => liftDiff x r (w i a)) := by
  have ht : W.Typed I (fun i a => diff (reduce r ∘ x) (w i a)) :=
    (tx.map (fun _ => reduce r)).sub ((ty.mono h.left_le).add (tz.mono h.right_le))
  have ha := hr.cool_on (b := s • P) ht (by
    intro a ha
    rw [temp_smul,temp_up]
    exact mul_le_mul_of_nonneg_left (hd a ha) hs)
  refine ((ha.add hz).map (fun _ => liftBox)).congr (.of_forall fun i => ?_)
  funext a
  change liftBox (diff (reduce r ∘ x) (w i a) + discarded (w i a)) = _
  rw [residual]
  rfl

theorem supply (h : I.Bisect J K) (hd : ∀ a ∈ I, temp a P ≤ d)
    (hp : ∀ a ∈ J, H ≤ temp a P) (hH : 0 ≤ H) (hs : 0 ≤ s)
    (tx : W.Typed I (fun i a => old x r (w i a)))
    (ty : W.Typed J (fun i a => witness (w i a)))
    (tz : W.Typed K (fun i a => discarded (w i a)))
    (fx : W.At 0 (fun i a => old x r (w i a)))
    (fy : W.At 0 (fun i a => witness (w i a)))
    (hr : W.At (up (s*d)) (fun i a => diff (reduce r ∘ x) (w i a)))
    (hz : W.At (s • P) (fun i a => discarded (w i a)))
    (hc : W.At (up (s*H)) (fun i a => vector r x (w i a)))
    (φ : ∀ i, (ι → ℤ) →+ G i) :
    W.Has (Probe.mask J 0 (up (s*H)) : Probe L I G)
      (fun i a => φ i (old x r (w i a) - keep (w i a))) := by
  have vp := lift_at x w h hd hs tx ty tz hr hz
  have vz : W.At 0 (fun i a => liftDiff x r (w i a)) :=
    ((fx.map (fun _ => reduce r)).sub fy).map (fun _ => liftBox)
  have vt : W.Typed I (fun i a => liftDiff x r (w i a)) :=
    ((tx.map (fun _ => reduce r)).sub (ty.mono h.left_le)).map (fun _ => liftBox)
  have ct : W.Typed I (fun i a => vector r x (w i a)) :=
    (tx.pair (ty.mono h.left_le)).of_factors (.of_forall fun i a b he =>
      determined x _ _ (congrArg Prod.fst he) (congrArg Prod.snd he))
  let g : ∀ i, (ι → ℤ) → G i := fun i => φ i
  have hm := mask_pair h.left_le (scale hs hp hd).1 (mul_nonneg hs hH)
    (vt.map g) (vz.map g) (vp.map g) (ct.map g) (hc.map g)
  refine hm.congr (.of_forall fun i => ?_)
  funext a
  rw [integer, map_add]
  rfl

end
end Erdos366.Splice
