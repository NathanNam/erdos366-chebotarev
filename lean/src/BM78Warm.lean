import BM78Fee
import BM78Tilt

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

def weight (tag : β → Sector) (F : V → Type) [∀ v, Fintype (F v)] (d : β → V → ℕ) :=
  ∑ k : Σ b, Σ v, Fin (d b v), (tag k.1).mass * Real.log (Fintype.card (F k.2.1))

def Paid (Γ : Ctx T P) (j : ∀ i, P i → ∀ b, Words F (d b)) (H z : ℝ) :=
  ∀ b v (a : Fin (d b v)), Γ.At (X := fun _ => F v)
    (fun _ => up (tempAt (|z| + H) z (d b v) a.val)) (fun i w => j i w b v a)

theorem slot_typed (ext : (warm T tag F d |z| z).Ext Γ j) (b : β) (v : V) (a : Fin (d b v)) :
    Γ.Typed (X := fun _ => F v) (tag b) (fun i w => j i w b v a) := by
  have ty : (warm T tag F d |z| z).Typed (X := fun _ => F v) (tag b)
      (fun _ y => y b v a) := .of_forall fun _ _ _ f => f b v a le_rfl
  exact ty.ext ext

theorem warm_slot (ext : (warm T tag F d |z| z).Ext Γ j) (b : β) (v : V) (a : Fin (d b v)) :
    Γ.At (X := fun _ => F v) (fun _ => up (|z| + level a z)) (fun i w => j i w b v a) := by
  have at0 : (warm T tag F d |z| z).At (X := fun _ => F v)
      (fun _ => up (|z| + level a z)) (fun _ y => y b v a) := by
    unfold warm
    rw [Ctx.at_shift]
    have eq : (fun _ : α => up (|z| + level a z)) - (fun _ => up |z|) =
        fun _ => up (level a z) := by funext i; simp [up_add]
    rw [eq]
    exact Erdos366.GateHeat.slot_at T tag F d z b v a
  exact at0.ext ext

end
end Erdos366.SupplyGate
