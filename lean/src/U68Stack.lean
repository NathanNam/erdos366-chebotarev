import U68Entry

namespace Erdos366.Product
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) {I : Sector} {f : ℝ → ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles


open Erdos366.Jets Erdos366.Action
open Erdos366.Cyclic Erdos366.Rho Erdos366.Sep
variable {E : Type} [Field E] [NumberField E] {n N l L m M j k c J d : ℕ} {b : Set ℝ}
variable {Z} {u : Tilt v.resPrime}

variable {α β γ : (prism v.resPrime).R E} {X r : ℝ} {g : ℝ → ℝ}
open Erdos366.Frob Erdos366.Tile
open Erdos366.Raise
open scoped Topology
variable {D : Type} [Finite D] [Nonempty D]

variable {X : Z.ι → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    {β : Type} (S : Finset β) (P : β → Probe Z.series I X)

theorem read_stack (w : ∀ i, D → X i) :
    ((stack 0 S P).read w : Read Z.series (fun _ => Env.atom I D)) =
      S.sup fun i => (P i).read w := by
  have ht : ∀ᶠ i in Z.U, (Env.atom I D).Typed I (w i) :=
    Eventually.of_forall fun _ => Env.typed_atom
  unfold stack
  split
  next h =>
    rw [← Finset.sup'_eq_sup h]
    exact map_finset_sup' (⟨(·.read w),fun A B => Probe.read_sup ht A B⟩ :
      SupHom (Probe Z.series I X) (Read Z.series (fun _ => Env.atom I D))) h P
  next h =>
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sup_empty,Probe.read_tap ht,Read.tap_zero]

theorem stack_interval (Q : Probe Z.series I X) (hQ : Probe.tap 0 ≤ Q)
    (hl : ∀ i ∈ S, Probe.tap 0 ≤ P i) (hu : ∀ i ∈ S, P i ≤ Q) :
    Probe.tap 0 ≤ stack 0 S P ∧ stack 0 S P ≤ Q := by
  unfold stack
  split
  next h =>
    obtain ⟨i,hi⟩ := h
    exact ⟨(hl i hi).trans (Finset.le_sup' P hi),Finset.sup'_le _ _ hu⟩
  next => exact ⟨le_rfl,hQ⟩

end
end Erdos366.Product
