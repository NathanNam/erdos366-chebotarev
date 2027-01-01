import AY78Aligned


namespace Erdos366.SharedEval
open Erdos366.TapPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open Erdos366.Literal
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.RawPacket
open Erdos366.DigitMotion
open Erdos366.Projection

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type}
    [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ Δ Ξ : Ctx T P} {Λ : Ctx T Q} {Ω : Ctx T D}
    {t : ℝ}

/-- Replay a single sequence of supplied attachments over three extensions.
All maps are shared, including the projection back to the old variables. -/
theorem three_paths (a : Aligned t Γ Δ Ξ)
    {f : ∀ i, P i → Q i} (x : Λ.Ext Γ f) (y : Λ.Ext Δ f) (z : Λ.Ext Ξ f)
    {j : ∀ i, D i → Q i} {b : Asymptotic u} (path : FreePath Λ Ω j b) :
    ∃ (E : α → Type) (_ : ∀ i, Finite (E i)) (_ : ∀ i, Nonempty (E i))
      (L H W : Ctx T E) (l : ∀ i, E i → P i) (w : ∀ i, E i → D i),
      Aligned t L H W ∧ FreePath Γ L l b ∧ FreePath Δ H l b ∧ FreePath Ξ W l b ∧
      Ω.Ext L w ∧ Ω.Ext H w ∧ Ω.Ext W w ∧ ∀ i r, f i (l i r) = j i (w i r) := by
  induction path with
  | start =>
    exact ⟨_,_,_,Γ,Δ,Ξ,fun _ => id,f,a,.start,.start,.start,x,y,z,fun _ _ => rfl⟩
  | @push D G _ _ _ _ Ω j b S v path h ih =>
    obtain ⟨E,_,_,L,H,W,l,w,A,p,q,r,u₀,u₁,um,eq⟩ := ih
    exact ⟨_,_,_,_,_,_,_,_,A.attach S (fun i e => v i (w i e)),
      .push p (h.ext u₀),.push q (h.ext u₁),.push r (h.ext um),
      u₀.att S v,u₁.att S v,um.att S v,fun i e => eq i e.1⟩

end
end Erdos366.SharedEval
