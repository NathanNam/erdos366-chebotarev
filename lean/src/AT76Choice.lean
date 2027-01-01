import AT76Quote
import AT76Exact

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


theorem realize_match (ht : Ordered I t) (hz : Stocks Γ z t)
    (y : Stable Γ I m z t x) (h : ℝ) : Matches Γ I m z t h x := by
  intro Q _ _ Δ j e v r
  exact port_comparison ht (stocks_pull hz e) (stable_pull y e) r h

theorem unique_price {r s : Asymptotic u} {q : Menu T P h}
    (ht : Ordered I t) (hz : Stocks Γ z t)
    (a : Quote Γ I m z t q r) (b : Quote Γ I m z t q s) : r = s := by
  obtain ⟨Q,_,_,Δ,j,c,v,p,y,rfl⟩ := b
  have k := extends_free p
  have f := compare_price a k (exact_chain p) (realize_match ht (stocks_pull hz k) y h)
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp f)).symm

theorem price {d : α → ℝ} (hd : Tendsto d (u : Filter α) atTop)
    (ht : Ordered I t) (hz : Stocks Γ z t) (m : δ → ∀ i, G i →+ G i →+ G i)
    (q : Menu T P h) : ∃! r, Quote Γ I m z t q r := by
  obtain ⟨r,a⟩ := quote_exists hd ht hz m q
  exact ⟨r,a,fun _ b => unique_price ht hz b a⟩

end
end Erdos366.TapPrice
