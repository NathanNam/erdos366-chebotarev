import AZ78Heated


namespace Erdos366.GuardShift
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
open Erdos366.SharedEval

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type}
    [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ Δ Ξ : Ctx T P} {Λ : Ctx T Q} {Ω : Ctx T D}
    {t : ℝ}
variable {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
variable {β δ : Type} {I : Sector} {r : Tree β δ}
    {m : δ → ∀ i, G i →+ G i →+ G i}
variable {x y : ∀ i, P i → G i} {J : Sector} {z : β → ∀ i, P i → G i}
    {j : ∀ i, Q i → P i}

theorem hot_eval {d : α → ℝ} (hd : Tendsto d (u : Filter α) atTop)
    (ht : Ordered I r) (hz : Stocks Γ z r) (m : δ → ∀ i, G i →+ G i →+ G i) :
    ∃ (Q : α → Type) (_ : ∀ i, Finite (Q i)) (_ : ∀ i, Nonempty (Q i))
      (Δ : Ctx T Q) (j : ∀ i, Q i → P i) (b : Asymptotic u) (v : ∀ i, Q i → G i),
      FreePath Γ Δ j b ∧ Heated Δ I m (pull z j) r v := by
  induction r generalizing P with
  | leaf B n =>
    refine ⟨P,_,_,Γ,fun _ => id,0,z n,.start,?_⟩
    exact fun _ hs => ⟨floor_up (x := z n) (J := B) hz hs,fun _ => rfl⟩
  | node J k l r il ir =>
    obtain ⟨Q,_,_,Δ,j,b,x,p,hx⟩ := il ht.2.2.1 hz.1
    obtain ⟨D,_,_,Ξ,l,c,y,q,hy⟩ :=
      ir ht.2.2.2 (stocks_pull (t := r) (z := z) hz.2 (extends_free p))
    obtain ⟨s,v⟩ := hot_node hd ht (hx.pullback (extends_free q)) hy
    exact ⟨_,_,_,_,_,_,_,.push (compose p q) s,v⟩

/-- Seed prices may drift. Existence of the shifted path suffices. -/
theorem path_shift {b : Asymptotic u} (h : FreePath Γ Λ j b) (s : α → Plane) :
    ∃ c, FreePath (Γ.shift s) (Λ.shift s) j c := by
  induction h with
  | start => exact ⟨0,.start⟩
  | @push Q G _ _ _ _ Δ k b R x _ ok ih =>
    obtain ⟨c,p⟩ := ih
    rw [Ctx.shift_att]
    exact ⟨_,.push p (Ctx.supplies_shift.mpr ok)⟩

end
end Erdos366.GuardShift
