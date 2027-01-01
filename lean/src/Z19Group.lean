import Z19Join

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
variable {δ : α → Type}

theorem group_reads (S : Finset α) (U : List β) (V : ∀ i, List (δ i))
    (D : β → Finset (Σ i, δ i)) (μ : (Σ i, δ i) → β)
    (hD : ∀ j z, z ∈ D j ↔ z.1 ∈ S ∧ μ z = j)
    (hU : ∀ j, j ∈ U) (hV : ∀ i z, z ∈ V i)
    (R : (Σ i, δ i) → Probe L I X) :
    U.foldr (fun j P => P ⊔ stack b (D j) R) (Probe.tap b) =
      stack b S (fun i => (V i).foldr (fun z P => P ⊔ R ⟨i,z⟩) (Probe.tap b)) := by
  let T := fun i => (V i).foldr (fun z P => P ⊔ R ⟨i,z⟩) (Probe.tap b)
  let Q := U.foldr (fun j P => P ⊔ stack b (D j) R) (Probe.tap b)
  have ht : Probe.tap b ≤ stack b S T :=
    stack_above b S T (fun i _ => fold_above b (V i) (fun z => R ⟨i,z⟩))
  have hq : Probe.tap b ≤ Q := fold_above b U (fun j => stack b (D j) R)
  have upQ := ((fold_bound b U (fun j => stack b (D j) R) Q).mp le_rfl).2
  have upT := (stack_bound b S T _ ht).mp le_rfl
  apply le_antisymm
  · refine (fold_bound b U _ _).mpr ⟨ht, fun j _ =>
      (stack_bound b _ _ _ ht).mpr ?_⟩
    rintro ⟨i,z⟩ hz
    exact ((fold_bound b (V i) (fun w => R ⟨i,w⟩) _).mp
      (upT i ((hD j _).mp hz).1)).2 z (hV i z)
  · refine (stack_bound b S _ Q hq).mpr fun i hi =>
      (fold_bound b (V i) _ Q).mpr ⟨hq, fun z _ => ?_⟩
    let j := μ ⟨i,z⟩
    exact (stack_bound b (D j) R Q hq).mp (upQ j (hU j)) _ ((hD j _).mpr ⟨hi,rfl⟩)

end
end Erdos366.Aligned
