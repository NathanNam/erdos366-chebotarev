import BI78Finish

namespace Erdos366.BinaryGate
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

open Erdos366.TapPrice
variable {P Q D : α → Type}
    [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T D}
    {j : ∀ i, Q i → P i} {e : ∀ i, D i ≃ P i} {b : Asymptotic u}

/-- Replay every supplied attachment along a relabelling, keeping the
original coordinates, the actual extra blocks and the total seed price. -/
theorem lift_path (p : FreePath Γ Δ j b) (w : Γ.Iso Ξ e) :
    ∃ (A : α → Type) (_ : ∀ i, Finite (A i)) (_ : ∀ i, Nonempty (A i))
      (Λ : Ctx T A) (k : ∀ i, A i → D i) (d : ∀ i, A i ≃ Q i),
      FreePath Ξ Λ k b ∧ Δ.Iso Λ d ∧ ∀ i x, e i (k i x) = j i (d i x) := by
  induction p with
  | start => exact ⟨_,_,_,Ξ,fun _ => id,e,.start,w,fun _ _ => rfl⟩
  | @push _ _ _ _ _ _ _ _ _ R x _ ok ih =>
    obtain ⟨A,_,_,Λ,k,d,f,h,c⟩ := ih
    exact ⟨_,_,_,_,_,_,.push f (h.supplies.mpr ok),h.att R x,fun i t => c i t.1⟩

end
end Erdos366.BinaryGate
