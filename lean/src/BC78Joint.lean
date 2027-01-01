import BC78Attach

namespace Erdos366.GateExpansion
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
open Erdos366.RawPacket Erdos366.DigitMotion Erdos366.Projection
open Erdos366.SharedEval Erdos366.GuardShift Erdos366.MatchCarry Erdos366.GateHeat
variable {α : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
    {I J B C : Sector} {H : ℝ}
variable {P Q : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {Γ : Ctx T P} {x : ∀ i, P i → G i}
variable {F : α → Type} [∀ i, Finite (F i)] [∀ i, AddCommGroup (F i)] {y : ∀ i, P i → F i}

theorem attach_both {d : α → ℝ} (hd : Tendsto d (u : Filter α) atTop)
    (j : J ≤ I) (hx : Floor Γ I x) (hy : Floor Γ I y) :
    ∃ (Q : α → Type) (_ : ∀ i, Finite (Q i)) (_ : ∀ i, Nonempty (Q i))
      (Δ : Ctx T Q) (l : ∀ i, Q i → P i) (b : Asymptotic u)
      (a : ∀ i, Q i → G i) (c : ∀ i, Q i → F i),
      FreePath Γ Δ l b ∧ Follows Δ I J (fun i => x i ∘ l i) a ∧
        Follows Δ I J (fun i => y i ∘ l i) c := by
  obtain ⟨Q,_,_,Δ,l,_,a,p,ha⟩ := attach_one hd j hx
  obtain ⟨D,_,_,Ξ,k,_,c,r,hc⟩ := attach_one hd j (floor_pull hy (extends_free p))
  have h := follows_pull ha (extends_free r)
  exact ⟨D,_,_,Ξ,_,_,_,_,compose p r,h,hc⟩

end
end Erdos366.GateExpansion
