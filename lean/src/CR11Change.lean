import CR11Base
namespace Erdos366.FixedTaps
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6200
open scoped Classical
open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw ProbeRequest)
open Erdos366.BaseChange Erdos366.FreshGate Erdos366.ReadingGate Erdos366.JointCost
open Erdos366.TapPrice Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.DualGate
open Erdos366.LeafScale Erdos366.ShadowGate Erdos366.RemovalGate Erdos366.SplitDigits
open Erdos366.ReturnGate Erdos366.LinearGate
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BillIdentity WindowPrice
open Erdos366.MixedGate

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q X : α → Type}
    [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    {A : ∀ i, Env (X i)} {Γ : Ctx T P} {Δ : Ctx T Q} {j : ∀ i, Q i → P i}

/-- Pull the representative of the entire reading back to the
initial context. The extension cannot inspect intermediate seed data. -/
def whole (R : Read T A) (x : ∀ i, P i → X i) : Request T P :=
  let p := Internal.Read.rep R
  ⟨p.Y,p.P,fun i => p.f i ∘ x i⟩

omit [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] in
theorem whole_eval (R : Read T A) (x : ∀ i, P i → X i) (Δ : Ctx T Q)
    (j : ∀ i, Q i → P i) :
    sequential [whole R x] Δ j = Δ.eval R (fun i => x i ∘ j i) := by
  rw [sequential,sequential,add_zero]
  rfl

/-- One charge for the entire joint reading, regardless of the order
or number of the taps and markers in the underlying presentation. -/
theorem chain_eval {a : Asymptotic u} (h : Chain Γ Δ j a)
    (R : Read T A) (x : ∀ i, P i → X i) :
    |Δ.eval R (fun i => x i ∘ j i) - Γ.eval R x| ≤ a := by
  have w := old_list h [whole R x]
  rw [whole_eval,whole_eval] at w
  exact w

/-- Use standard parts only on a bounded difference. -/
theorem st_bound {z : Asymptotic u} {b : ℝ} (h : |z| ≤ Asymptotic.const u b) :
    |Asymptotic.st z| ≤ b := by
  obtain ⟨lo,hi⟩ := abs_le.mp h
  have h₀ : Asymptotic.const u (-b) ≤ z := by rw [map_neg]; exact lo
  apply (Asymptotic.const_le (u := u)).mp
  rw [Asymptotic.const_abs, Asymptotic.const_st h₀ hi]
  exact h

theorem chain_st {a : Asymptotic u} {b : ℝ} (h : Chain Γ Δ j a)
    (ha : a ≤ Asymptotic.const u b)
    (R : Read T A) (x : ∀ i, P i → X i) :
    |Asymptotic.st (Δ.eval R (fun i => x i ∘ j i)) - Asymptotic.st (Γ.eval R x)| ≤ b := by
  rw [← map_sub]
  exact st_bound ((chain_eval h R x).trans ha)

end
end Erdos366.FixedTaps
