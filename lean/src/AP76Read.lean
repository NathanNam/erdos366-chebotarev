import AP76Supply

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

def readings (T : Series u) (Γ : Env (Space X ι r q)) (x : X → ι → ℤ)
    (P Q : Plane) (d e H s : ℝ) : Read T (fun _ : α => Γ) :=
  (Read.tap (up (s*d)) (fun _ w => diff (reduce r ∘ x) w.1) ⊔
   Read.tap (s • P) (fun _ w => discarded w.1) ⊔
   Read.tap (up (s*H)) (fun _ w => vector r x w.1)) ⊔
  (Read.tap (up (s*e)) (fun _ => diff (reduce q ∘ keep)) ⊔
   Read.tap (s • Q) (fun _ => discarded) ⊔
   Read.tap (up (s*H)) (fun _ => vector q keep))

omit [Fintype X] [Nonempty X] in
theorem read_types (tx : A.Typed I x) :
    let Γ := scene A U K J V ι r q
    Γ.Typed I (input x r q) ∧ Γ.Typed U (fun w => witness w.1) ∧
      Γ.Typed K (fun w => discarded w.1) ∧ Γ.Typed J witness ∧ Γ.Typed V discarded := by
  exact ⟨input_type tx,(fun _ _ z => z.1.2.1 le_rfl),
    (fun _ _ z => z.1.2.2 le_rfl),y_type _ J V ι q,z_type _ J V ι q⟩

theorem seen_pair (h : I.Bisect U K) (k : U.Bisect J V)
    (a : Sites Y S H r I U K P d) (b' : Sites (Y+S) S H q U J V Q e)
    (hH : 0 ≤ H) (hs : 0 ≤ s)
    (tx : A.Typed I x) (w : W.Val (fun _ => Space X ι r q))
    (hw : W.Sees (readings T (scene A U K J V ι r q) x P Q d e H s) w)
    (φ : ∀ i, (ι → ℤ) →+ G i) :
    W.Has (Probe.mask J 0 (up (s*H)) : Probe T I G)
      (fun i v => φ i (input x r q (w i v) - output (w i v))) := by
  unfold readings at hw
  obtain ⟨f,g⟩ := World.sees_sup.mp hw
  obtain ⟨f',c₁⟩ := World.sees_sup.mp f
  obtain ⟨r₁,z₁⟩ := World.sees_sup.mp f'
  obtain ⟨g',c₂⟩ := World.sees_sup.mp g
  obtain ⟨r₂,z₂⟩ := World.sees_sup.mp g'
  have hw' := r₁.assigns
  obtain ⟨t₁,t₂,t₃,t₄,t₅⟩ :=
    read_types (U := U) (K := K) (J := J) (V := V) (r := r) (q := q) tx
  exact two_supply x w h k a b' hH hs
    (hw'.typed (.of_forall fun _ => t₁)) (hw'.typed (.of_forall fun _ => t₂))
    (hw'.typed (.of_forall fun _ => t₃)) (hw'.typed (.of_forall fun _ => t₄))
    (hw'.typed (.of_forall fun _ => t₅))
    (hw'.zero.map (fun _ => input x r q)) (hw'.zero.map (fun _ w => witness w.1))
    (hw'.zero.map (fun _ => witness))
    (World.sees_tap.mp r₁).2 (World.sees_tap.mp z₁).2 (World.sees_tap.mp c₁).2
    (World.sees_tap.mp r₂).2 (World.sees_tap.mp z₂).2 (World.sees_tap.mp c₂).2 φ

end
end Erdos366.Nested
