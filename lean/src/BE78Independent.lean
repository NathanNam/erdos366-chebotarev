import BE78Swap

namespace Erdos366.ForestGate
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
open Erdos366.GateExpansion
variable {α β δ V : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
    {I B C J : Sector} {v : V} {d : β → V → ℕ}
    {k : ℕ} {K D ε ρ h Z s : ℝ} {c : β → ℝ} {tag : β → Sector} {l r : Tree β δ}
    {R : α → Type} [∀ i, CommRing (R i)] [∀ i, Finite (R i)]
    {F : α → Type} [∀ i, Field (F i)] [∀ i, Finite (F i)]
    {t : ∀ i, R i} {q : ∀ i, R i →+* F i}
variable {P Q : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] {Γ : Ctx T P}
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] {Δ : Ctx T Q} {j : ∀ i, Q i → P i}
    {A : V → Type} {e : ∀ i, P i → ∀ b, Words A (d b)}
    {f : ∀ b, ℕ → ∀ i, Words A (d b) → R i}
    {z : ∀ i, P i → R i} {w : ℕ → ∀ i, P i → F i}
variable [Fintype β] [Fintype V] [∀ v, Fintype (A v)] [∀ v, Nonempty (A v)]

theorem reading_change {z' : Signal P R} {w' : ℕ → Signal P F} {m : β → ℕ}
    (ext : (warm T tag A d |s| s).Ext Γ e) (ho : Situated I r) (lab : labels tag r)
    (a : Reads Γ I k m t q (feedDigits f e) r z w)
    (b : Reads Γ I k m t q (feedDigits f e) r z' w') :
    Close Γ (rootSector r) z z' ∧ ∀ n ≤ k, Close Γ (rootSector r) (w n) (w' n) := by
  induction r generalizing z z' w w' with
  | leaf B l =>
    obtain rfl := (show B = tag l from lab)
    obtain ⟨hz,hw⟩ := a
    obtain ⟨hz',hw'⟩ := b
    subst z z'
    constructor
    · exact same (initial ext l (fun i u => ((List.finRange (k+1)).map
        fun n : Fin (k+1) => t i ^ n.val * f l n.val i u).sum))
    · intro n hn
      rw [hw n hn,hw' n hn]
      exact same (initial ext l (fun i u => if n < m l then q i (f l n i u) else 0))
  | node J g l r il ir =>
    obtain ⟨x,u,y,v,hx,hy,p,w₁⟩ := a
    obtain ⟨x',u',y',v',hx',hy',p',w₂⟩ := b
    obtain ⟨left,lu⟩ := il ho.2.2.1 lab.1 hx hx'
    obtain ⟨right,rv⟩ := ir ho.2.2.2 lab.2 hy hy'
    have hl := ambient ho.2.2.1
    have hr := ambient ho.2.2.2
    refine ⟨⟨p.1,p'.1,fun H => ?_⟩,fun n hn => ⟨(w₁ n hn).1,(w₂ n hn).1,fun H => ?_⟩⟩
    · exact GateExpansion.transfer ho.1 (p.2 Γ.ext_refl) (p'.2 Γ.ext_refl)
        (product_mask ho.2.1 hl hr ho.1 left right H)
    · refine GateExpansion.transfer ho.1 ((w₁ n hn).2 Γ.ext_refl) ((w₂ n hn).2 Γ.ext_refl) ?_
      exact sum_mask (x := u) (x' := u') (y := fun i => v (n-i)) (y' := fun i => v' (n-i))
        ho.2.1 hl hr ho.1 (List.range (n+1))
        (fun i hi => lu i ((Nat.le_of_lt_succ (List.mem_range.mp hi)).trans hn))
        (fun i _ => rv _ ((Nat.sub_le n i).trans hn)) H

end
end Erdos366.ForestGate
