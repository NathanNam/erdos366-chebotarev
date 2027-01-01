import SK185Compose
import SK185Full
import SK185Sweep

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

open Erdos366.Skeleton.BasisUse Erdos366.BatchGate Erdos366.RingGate
variable {E : Type} [Field E] [NumberField E] {N : ℕ}
  {A B : Type} [Fintype A] [Fintype B]

theorem second185 {X : ℝ} (hx : 2 ≤ X) (hN : (N:ℝ) ≤ X) (l : ℕ)
    (W : Matrix (Fin N) A (𝓞 E)) (hw : ∀ i j, box185 (X^l) (W i j : E))
    (q : Fin N → ℕ) (hp : ∀ j, (q j).Prime)
    (hfull : ∀ j, ∀ v : PPlace E (q j), fullAt v.val W)
    (v : Module.Basis (Fin N) E (Fin N → E)) (hv : ∀ i j, box185 (X^l) (v i j))
    {p : ℕ} (hs : ∀ z : E,
      box185 (X^(2*degree185 (2*l+1) (Fintype.card (A ⊕ Fin N))+1)) z → safe p z)
    (gain : Fin N → ℝ) (ord : A ≃ Fin (Fintype.card A)) :
    sweepUse p (Matrix.of fun i a => ∑ j, v i j * (W j a : E)) gain ord := by
  have hi : LinearIndependent E (fun j a => (W j a : E)) := by
    cases isEmpty_or_nonempty (Fin N) with
    | inl h => exact Fintype.linearIndependent_iff.mpr fun _ _ i => isEmptyElim i
    | inr h =>
      let i : Fin N := Classical.choice h
      let : Fact (q i).Prime := ⟨hp i⟩
      let w : PPlace E (q i) := Classical.ofNonempty
      exact full185 w.val W (hfull i w)
  exact sweep185 hx hN (2*l+1) _ (fun i a =>
    kernelDot185 hx hN l (hv i) (fun j => hw j a)) (composed185 v _ hi) hs gain ord

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.second185
