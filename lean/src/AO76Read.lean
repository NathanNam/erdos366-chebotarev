import AO76World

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

variable [Fintype X] [Nonempty X] [Fintype ι] [DecidableEq ι] {A : Env X}
    (x : X → ι → ℤ)

omit [Nonempty X] [Fintype X] in
theorem old_type (hx : A.Typed I x) (r : ℕ) :
    (arena A J K (Box ι r)).Typed I (old x r) := fun _ _ h => hx h.1

omit [Nonempty X] [Fintype X] in
theorem y_type (A : Env X) (J K : Sector) (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℕ) :
    (arena A J K (Box ι r)).Typed J witness := fun _ _ h => h.2.1 le_rfl

omit [Nonempty X] [Fintype X] in
theorem z_type (A : Env X) (J K : Sector) (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℕ) :
    (arena A J K (Box ι r)).Typed K discarded := fun _ _ h => h.2.2 le_rfl

/-- The actual three above-floor taps dominate the mask of every additive
image. No extra reading of the lift or of the residual at P is required. -/
theorem read_mask (r : ℕ) (h : I.Bisect J K) (ht : A.Typed I x)
    (hd : ∀ a ∈ I, temp a P ≤ d) (hp : ∀ a ∈ J, H ≤ temp a P) (hH : 0 ≤ H)
    (hs : 0 ≤ s) (φ : ∀ i, (ι → ℤ) →+ G i) :
    let B := fun _ : α => arena A J K (Box ι r)
    ((Probe.mask J 0 (up (s*H)) : Probe L I G).read
      (fun i w => φ i (old x r w - keep w)) : Read L B) ≤
      Read.tap (up (s*d)) (fun _ => diff (reduce r ∘ x)) ⊔
      Read.tap (s • P) (fun _ => discarded) ⊔
      Read.tap (up (s*H)) (fun _ => vector r x) := by
  dsimp only
  have tx := old_type (J := J) (K := K) x ht r
  have ty := y_type A J K ι r
  have tz := z_type A J K ι r
  have tf (i : α) : (arena A J K (Box ι r)).Typed I (fun w => φ i (old x r w - keep w)) := by
    intro a b e
    dsimp only [keep]
    rw [tx e]
    exact congrArg (fun y => φ i (old x r b - liftBox y)) (ty.mono h.left_le e)
  apply Read.le_iff.mpr
  intro W w hw
  obtain ⟨hrz,hc⟩ := World.sees_sup.mp hw
  obtain ⟨hr,hz⟩ := World.sees_sup.mp hrz
  have ha := hr.assigns
  apply (World.sees_read (Eventually.of_forall tf)).mpr
  exact ⟨ha, supply x w h hd hp hH hs
    (ha.typed (.of_forall fun _ => tx)) (ha.typed (.of_forall fun _ => ty))
    (ha.typed (.of_forall fun _ => tz)) (ha.zero.map (fun _ => old x r))
    (ha.zero.map (fun _ => witness))
    (World.sees_tap.mp hr).2 (World.sees_tap.mp hz).2 (World.sees_tap.mp hc).2 φ⟩

end
end Erdos366.Splice
