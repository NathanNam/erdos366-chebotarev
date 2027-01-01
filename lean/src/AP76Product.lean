import AP76Share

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
variable {B C I J : Sector} {h : ℝ} {P : Plane}
  {D E : α → Type} [∀ i, Finite (D i)] [∀ i, Finite (E i)]
  [∀ i, AddCommGroup (D i)] [∀ i, AddCommGroup (E i)]
  {x x' : W.Val D} {y y' : W.Val E}

/- A biadditive law is needed later to change inputs. A single tap
transfers through any pointwise computation. -/
omit [∀ i, Finite (D i)] [∀ i, Finite (E i)] [∀ i, AddCommGroup (D i)]
  [∀ i, AddCommGroup (E i)] in
theorem compute_mask (f : ∀ i, D i → E i → G i) (l : B ≤ I) (r : C ≤ I) (j : J ≤ I)
    (hp : ∀ t ∈ J, h ≤ temp t P)
    (tx : W.Typed B x) (ty : W.Typed C y)
    (fx : W.At 0 x) (fy : W.At 0 y) (px : W.At P x) (py : W.At P y) :
    W.Has (Probe.mask J 0 (up h) : Probe T I G)
      (fun i w => f i (x i w) (y i w)) := by
  have t := (tx.mono l).map₂ (ty.mono r) f
  exact (World.has_sup.mpr ⟨World.has_tap.mpr ⟨t,fx.map₂ fy f⟩,
    World.has_tap.mpr ⟨t,px.map₂ py f⟩⟩).mono (two_sites j hp)

omit [∀ i, Finite (D i)] [∀ i, Finite (E i)] in
theorem raw_change (f : ∀ i, D i →+ E i →+ G i)
    (l : B ≤ I) (r : C ≤ I) (j : J ≤ I)
    (g : Shares B C J) (hh : 0 ≤ h)
    (tx : W.Typed B x) (tx' : W.Typed B x') (ty : W.Typed C y) (ty' : W.Typed C y')
    (fx : W.At 0 x) (fx' : W.At 0 x') (fy : W.At 0 y) (fy' : W.At 0 y')
    (dx : W.At (up h) (x-x')) (dy : W.At (up h) (y-y')) :
    W.Has (Probe.mask J 0 (up (h/3)) : Probe T I G)
      (fun i w => f i (x i w) (y i w) - f i (x' i w) (y' i w)) := by
  obtain ⟨p,q,h₁,h₂,h₃,h₄,h₅,h₆⟩ := share_sites g hh
  let F : ∀ i, D i → E i → G i := fun i a b => f i a b
  have m := compute_mask F l r j h₅ (tx.sub tx') ty (fx.sub fx') fy
    (dx.cool_on (tx.sub tx') (by simpa using h₁)) (fy.cool_on ty (by simpa using h₂))
  have n := compute_mask F l r j h₆ tx' (ty.sub ty') fx' (fy.sub fy')
    (fx'.cool_on tx' (by simpa using h₃)) (dy.cool_on (ty.sub ty') (by simpa using h₄))
  refine (m.add n).congr (.of_forall fun i => ?_)
  funext w
  change f i (x i w - x' i w) (y i w) + f i (x' i w) (y i w - y' i w) = _
  rw [map_sub, AddMonoidHom.sub_apply, map_sub, sub_add_sub_cancel]

end
end Erdos366.Nested
