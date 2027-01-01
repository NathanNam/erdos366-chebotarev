import Y19Stack

namespace Erdos366.Aligned
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost

open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag
attribute [local instance] Erdos366.Columns.library_profiles
open Erdos366.Diagonal Erdos366.Sep
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
    {X : ι → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    {α β : Type} (b : Plane)

theorem stack_bound (S : Finset α) (R : α → Probe L I X) (Q : Probe L I X)
    (h : Probe.tap b ≤ Q) : stack b S R ≤ Q ↔ ∀ i ∈ S, R i ≤ Q := by
  by_cases hS : S.Nonempty
  · rw [stack,dite_eq_left hS]
    exact ⟨fun e _ hi => (Finset.le_sup' R hi).trans e,Finset.sup'_le hS R⟩
  · simp [stack,Finset.not_nonempty_iff_eq_empty.mp hS,h]

theorem stack_above (S : Finset α) (R : α → Probe L I X)
    (h : ∀ i ∈ S, Probe.tap b ≤ R i) : Probe.tap b ≤ stack b S R := by
  by_cases hS : S.Nonempty
  · obtain ⟨i,hi⟩ := hS
    rw [stack,dite_eq_left (show S.Nonempty from ⟨i,hi⟩)]
    exact (h i hi).trans (Finset.le_sup' R hi)
  · rw [stack,dite_eq_right hS]

theorem fold_bound (U : List α) (R : α → Probe L I X) (Q : Probe L I X) :
    U.foldr (fun i P => P ⊔ R i) (Probe.tap b) ≤ Q ↔
      Probe.tap b ≤ Q ∧ ∀ i ∈ U, R i ≤ Q := by
  induction U with
  | nil => simp
  | cons j U ih =>
    simp only [List.foldr_cons,sup_le_iff,ih,List.forall_mem_cons]
    tauto

theorem fold_above (U : List α) (R : α → Probe L I X) :
    Probe.tap b ≤ U.foldr (fun i P => P ⊔ R i) (Probe.tap b) := by
  exact ((fold_bound b U R _).mp le_rfl).1

end
end Erdos366.Aligned
