import AT76Gate

namespace Erdos366.TapPrice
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
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T D}
    {j : ∀ i, Q i → P i} {l : ∀ i, D i → Q i}
    {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {x y : ∀ i, P i → G i} {I J : Sector} {h a : ℝ}

variable {β δ : Type} {t : Tree β δ}
    {m : δ → ∀ i, G i →+ G i →+ G i} {z : β → ∀ i, P i → G i}


/-- Evaluate *before* any shadow is installed. The seed total is explicitly
tracked by FreePath. At a gate the new input can depend on earlier seeds. -/
theorem evaluate {d : α → ℝ} (hd : Tendsto d (u : Filter α) atTop)
    (ht : Ordered I t) (hz : Stocks Γ z t) (m : δ → ∀ i, G i →+ G i →+ G i) :
    ∃ (Q : α → Type) (_ : ∀ i, Finite (Q i)) (_ : ∀ i, Nonempty (Q i))
      (Δ : Ctx T Q) (j : ∀ i, Q i → P i) (b : Asymptotic u) (v : ∀ i, Q i → G i),
      FreePath Γ Δ j b ∧ Stable Δ I m (pull z j) t v := by
  induction t generalizing P with
  | leaf B n =>
    refine ⟨P,_,_,Γ,fun _ => id,0,z n,.start,hz,?_⟩
    intro Q _ _ Δ j e
    rfl
  | node J k t r il ir =>
    obtain ⟨Q,_,_,Δ,j,b,x,p,hx⟩ := il ht.2.2.1 hz.1
    obtain ⟨D,_,_,Ξ,l,c,y,q,hy⟩ :=
      ir ht.2.2.2 (stocks_pull (t := r) (z := z) hz.2 (extends_free p))
    obtain ⟨s,v⟩ := gate_eval hd ht (stable_pull hx (extends_free q)) hy
    exact ⟨_,_,_,_,_,_,_,.push (compose p q) s,v⟩

end
end Erdos366.TapPrice
