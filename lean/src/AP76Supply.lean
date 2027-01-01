import AP76Space
import AP76Choice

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

variable {I U J K V : Sector} {P Q : Plane} {d e H s Y S : ℝ} {r q : ℕ}
variable {α : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
  {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]

variable {X ι : Type} (x : X → ι → ℤ) (w : W.Val (fun _ => Space X ι r q))

/-- No floor tap on a whole assignment is needed here. We use only the
original value and the two fresh retained residues at the floor. -/
theorem two_supply (h : I.Bisect U K) (k : U.Bisect J V)
    (a : Sites Y S H r I U K P d) (b : Sites (Y+S) S H q U J V Q e)
    (hH : 0 ≤ H) (hs : 0 ≤ s)
    (tx : W.Typed I (fun i v => input x r q (w i v)))
    (ty : W.Typed U (fun i v => witness (w i v).1))
    (tz : W.Typed K (fun i v => discarded (w i v).1))
    (ty' : W.Typed J (fun i v => witness (w i v)))
    (tz' : W.Typed V (fun i v => discarded (w i v)))
    (fx : W.At 0 (fun i v => input x r q (w i v)))
    (fy : W.At 0 (fun i v => witness (w i v).1))
    (fy' : W.At 0 (fun i v => witness (w i v)))
    (hr : W.At (up (s*d)) (fun i v => diff (reduce r ∘ x) (w i v).1))
    (hz : W.At (s • P) (fun i v => discarded (w i v).1))
    (hc : W.At (up (s*H)) (fun i v => vector r x (w i v).1))
    (hr' : W.At (up (s*e)) (fun i v => diff (reduce q ∘ keep) (w i v)))
    (hz' : W.At (s • Q) (fun i v => discarded (w i v)))
    (hc' : W.At (up (s*H)) (fun i v => vector q keep (w i v)))
    (φ : ∀ i, (ι → ℤ) →+ G i) :
    W.Has (Probe.mask J 0 (up (s*H)) : Probe T I G)
      (fun i v => φ i (input x r q (w i v) - output (w i v))) := by
  obtain ⟨_,_,_,hd,hp,_⟩ := a
  obtain ⟨_,_,_,he,hq,_⟩ := b
  have first := supply (W := W) x (fun i v => (w i v).1) h hd hp hH hs tx ty tz fx fy hr hz hc φ
  have second := supply (W := W) keep w k he hq hH hs
    (ty.map (fun _ => liftBox)) ty' tz' (fy.map (fun _ => liftBox)) fy' hr' hz' hc' φ
  let vx : W.Val G := fun i v => φ i (input x r q (w i v))
  let vy : W.Val G := fun i v => φ i (interim (w i v))
  let vz : W.Val G := fun i v => φ i (output (w i v))
  have f₁ : W.Has (Probe.mask U 0 (up (s*H)) : Probe T I G) (vx-vy) := by
    refine first.congr (.of_forall fun i => ?_)
    funext v
    rw [map_sub]
    rfl
  have g₁ : W.Has (Probe.mask J 0 (up (s*H)) : Probe T U G) (vy-vz) := by
    refine second.congr (.of_forall fun i => ?_)
    funext v
    rw [map_sub]
    rfl
  have th : ∀ t ∈ U, temp t 0 ≤ temp t (up (s*H)) := by
    intro t _
    simpa using mul_nonneg hs hH
  refine (nested k.left_le h.left_le th f₁ g₁).congr (.of_forall fun i => ?_)
  funext v
  rw [map_sub]
  rfl

end
end Erdos366.Nested
