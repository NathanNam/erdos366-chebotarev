import X19CapSub
import S14AddStack

namespace Erdos366.Bands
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
    {α : Type}

theorem stack_pair (a : Plane) (S : Finset α) (P Q : α → Probe L I X) :
    stack a S (fun i => P i ⊔ Q i) = stack a S P ⊔ stack a S Q := by
  by_cases h : S.Nonempty
  · simp only [stack,dite_eq_left h]
    refine le_antisymm (Finset.sup'_le h _ fun i hi =>
      sup_le_sup (Finset.le_sup' P hi) (Finset.le_sup' Q hi)) (sup_le ?_ ?_)
    · exact Finset.sup'_le h _ fun i hi =>
        le_sup_left.trans (Finset.le_sup' (fun j => P j ⊔ Q j) hi)
    · exact Finset.sup'_le h _ fun i hi =>
        le_sup_right.trans (Finset.le_sup' (fun j => P j ⊔ Q j) hi)
  · simp only [stack,dite_eq_right h,sup_idem]

theorem stack_pull (a : Plane) (S : Finset α) (P : α → Probe L I X) (f : ∀ i, X i →+ X i) :
    (stack a S P).pull a f = stack a S (fun i => (P i).pull a f) := by
  by_cases h : S.Nonempty
  · simp only [stack,dite_eq_left h]
    exact map_finset_sup' (⟨(·.pull a f),fun A B => Probe.pull_sup f A B a⟩ :
      SupHom (Probe L I X) (Probe L I X)) h P
  · simp only [stack,dite_eq_right h,Probe.pull_tap]

/-- Lower the origin once, then use bounded-probe additivity. -/
theorem lower_at (a : Plane) (P : Probe L I X) (M : BProbe L I X)
    (hl : Probe.tap a ≤ P) (hu : P ≤ M.raw.shift a) :
    ∃ Q : BProbe L I X, Q ≤ M ∧ Q.raw.shift a = P := by
  have e : (P.shift (-a)).shift a = P := by
    rw [Probe.shift_shift,neg_add_cancel,Probe.shift_zero]
  have h₁ : Probe.tap 0 ≤ P.shift (-a) := by
    apply (Probe.shift_le_shift_iff (a := a)).mp
    rw [Probe.shift_tap,zero_add,e]
    exact hl
  have h₂ : P.shift (-a) ≤ M.raw := by
    apply (Probe.shift_le_shift_iff (a := a)).mp
    rw [e]
    exact hu
  exact ⟨⟨P.shift (-a),h₁,BProbe.bd_of_le h₂⟩,h₂,e⟩

end
end Erdos366.Bands
