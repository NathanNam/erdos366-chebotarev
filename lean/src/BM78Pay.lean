import BM78Buy
import BM78Warm

namespace Erdos366.SupplyGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.SharedEval
open Erdos366.ReplaceGate Erdos366.SiteGate
variable {α : Type} {u : Ultrafilter α} {T : Series u}

open Erdos366.TapPrice Erdos366.QuotientTerm Erdos366.BinaryGate Erdos366.RecursiveGate
open Erdos366.RawPacket Erdos366.DigitMotion Erdos366.VectorGate

variable {V β : Type} [Fintype V] [Fintype β] {F : V → Type}
    [∀ v, Field (F v)] [∀ v, Fintype (F v)] {I J : Sector}
    {tag : β → Sector} {d : β → V → ℕ} {s : Tree β Unit} {n N : V → ℕ}
open Erdos366.JointGate Erdos366.GuardShift 
open Erdos366.FreshGate (ambient)
variable {P : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    {Γ Δ : Ctx T P} {z H h δ : ℝ} {j : ∀ i, P i → ∀ b, Words F (d b)}

theorem pay_all (ext : (warm T tag F d |z| z).Ext Γ j) (hh : 0 ≤ H) :
    ∃ Δ : Ctx T P, Γ.Ext Δ (fun _ => id) ∧ Γ.A = Δ.A ∧
      Δ.price - Γ.price ≤ Asymptotic.const u (weight tag F d * H) ∧ Paid Δ j H z := by
  let L := Σ b, Σ v, Fin (d b v)
  obtain ⟨Δ,e,a,c,r⟩ := purchase (ι := L) (Γ := Γ)
    (K := fun k => F k.2.1) (tag := fun k => tag k.1)
    (a := fun k => |z| + level k.2.2 z) (x := fun k i w => j i w k.1 k.2.1 k.2.2)
    (fun k => slot_typed ext _ _ _) (fun k => warm_slot ext _ _ _)
    (fun k => by linarith only [level_lower k.2.2 (le_refl |z|)]) hh Finset.univ
  refine ⟨Δ,e,a,c,?_⟩
  intro b v t
  have eq : tempAt (|z|+H) z (d b v) t.val = |z| + level t z + H := by
    unfold tempAt level
    ring
  rw [eq]
  exact r ⟨b,v,t⟩ (Finset.mem_univ _)

end
end Erdos366.SupplyGate
