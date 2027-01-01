import AP76Read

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
variable {X ι : Type} [Fintype X] [Nonempty X] [Fintype ι] [DecidableEq ι]
  {A : Env X} {L : PriceModel} {b : Body L X} {x : X → ι → ℤ}
variable {α : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
  {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]

theorem read_pair (h : I.Bisect U K) (k : U.Bisect J V)
    (a : Sites Y S H r I U K P d) (b' : Sites (Y+S) S H q U J V Q e)
    (hH : 0 ≤ H) (hs : 0 ≤ s)
    (tx : A.Typed I x) (φ : ∀ i, (ι → ℤ) →+ G i) :
    let Γ := scene A U K J V ι r q
    ((Probe.mask J 0 (up (s*H)) : Probe T I G).read
      (fun i w => φ i (input x r q w - output w)) : Read T (fun _ : α => Γ)) ≤
      readings T Γ x P Q d e H s := by
  have tf (i : α) : (scene A U K J V ι r q).Typed I
      (fun w => φ i (input x r q w - output w)) := by
    intro u v w
    dsimp only
    rw [input_type tx w,(output_type A U K J V ι r q).mono (k.left_le.trans h.left_le) w]
  apply Read.le_iff.mpr
  intro R w hw
  exact (World.sees_read (Eventually.of_forall tf)).mpr
    ⟨hw.assigns,seen_pair h k a b' hH hs tx w hw φ⟩

/-- At the terminal height the retained value agrees with every
target fragment satisfying the congruence at that height. -/
theorem image_pair (h : I.Bisect U K) (k : U.Bisect J V)
    (a : Sites Y S H r I U K P d) (b' : Sites (Y+S) S H q U J V Q e)
    (hH : 0 ≤ H) (hs : 0 ≤ s)
    (tx : A.Typed I x) (w : W.Val (fun _ => Space X ι r q))
    (hw : W.Sees (readings T (scene A U K J V ι r q) x P Q d e H s) w)
    (φ : ∀ i, (ι → ℤ) →+ G i) :
    let a₀ : W.Val G := fun i v => φ i (input x r q (w i v))
    let a₂ : W.Val G := fun i v => φ i (output (w i v))
    W.Has (Probe.tap 0 : Probe T J G) a₂ ∧
    W.Has (Probe.mask J 0 (up (s*H)) : Probe T I G) (a₀-a₂) ∧
    (∃ z : W.Val G, W.Has (Probe.tap 0 : Probe T J G) z ∧
      W.Has (Probe.mask J 0 (up (s*H)) : Probe T I G) (a₀-z)) ∧
    ∀ z : W.Val G, W.Typed J z →
      W.Has (Probe.mask J 0 (up (s*H)) : Probe T I G) (a₀-z) → W.At (up (s*H)) (a₂-z) := by
  intro a₀ a₂
  have ha := hw.assigns
  let g : ∀ i, (ι → ℤ) → G i := fun i => φ i
  have t₀ : W.Typed I a₀ := (ha.typed (.of_forall fun _ => input_type tx)).map g
  have f₀ : W.At 0 a₀ := (ha.zero.map (fun _ => input x r q)).map g
  have t₂ : W.Typed J a₂ := (ha.typed (.of_forall fun _ => output_type A U K J V ι r q)).map g
  have f₂ : W.At 0 a₂ := (ha.zero.map (fun _ => output)).map g
  have m : W.Has (Probe.mask J 0 (up (s*H)) : Probe T I G) (a₀-a₂) := by
    refine (seen_pair h k a b' hH hs tx w hw φ).congr (.of_forall fun i => ?_)
    funext v
    rw [map_sub]
    rfl
  exact ⟨World.has_tap.mpr ⟨t₂,f₂⟩,m,Nested.compare (k.left_le.trans h.left_le) t₀ f₀ t₂ m⟩

end
end Erdos366.Nested
