import AZ78List
import AZ78Eval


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
variable {κ : Type} {F : κ → α → Type}
    [∀ j i, Finite (F j i)] [∀ j i, AddCommGroup (F j i)]
    {π : ∀ j i, G i →+ F j i} {q : List κ}
    {a b c : κ → ℝ} {h₀ h₁ hm : ℝ}
    {ha : ∀ j, a j ≤ h₀} {hb : ∀ j, b j ≤ h₁} {hc : ∀ j, c j ≤ hm}
    {p₀ p₁ pm : Asymptotic u}

omit [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)] in
theorem stocks_up (h : Stocks Γ z r) {s : ℝ} (hs : 0 ≤ s) :
    Stocks (Γ.shift (rise s)) z r := by
  induction r with
  | leaf B n => exact floor_up (x := z n) (J := B) h hs
  | node _ _ _ _ il ir => exact ⟨il h.1,ir h.2⟩

theorem price_eq {d : α → ℝ} (hd : Tendsto d (u : Filter α) atTop)
    (ht : Ordered I r) (hz : Stocks Γ z r) {s : ℝ} (hs : 0 ≤ s)
    (he : b = fun k => a k + s)
    (l : Reads Γ I m z r π q a ha p₀)
    (w : Reads (Γ.shift (rise s)) I m z r π q b hb p₁) : p₀ = p₁ := by
  obtain ⟨Q,_,_,Λ,j,_,v,p,hot⟩ := hot_eval hd ht hz m
  obtain ⟨_,ps⟩ := path_shift p (rise s)
  have first := read_eq ht hz l p hot.start
  have second := read_eq ht (stocks_up hz hs) w ps (hot s hs)
  rw [he,list_shift] at second
  exact first.symm.trans second

/-- Uniform upward translation of the context and requested heights preserves
the joint incremental price. Each schedule may use its own upper ceiling. -/
theorem reads_up {d : α → ℝ} (hd : Tendsto d (u : Filter α) atTop)
    (ht : Ordered I r) (hz : Stocks Γ z r) {s : ℝ} (hs : 0 ≤ s)
    (he : b = fun k => a k + s) :
    Reads Γ I m z r π q a ha p₀ ↔
    Reads (Γ.shift (rise s)) I m z r π q b hb p₀ := by
  obtain ⟨_,l,_⟩ := projection_price hd ht hz m (menu T P (rootSector r) π q a ha)
  obtain ⟨_,w,_⟩ := projection_price hd ht (stocks_up hz hs) m (menu T P (rootSector r) π q b hb)
  constructor
  · intro r₀
    rw [price_eq hd ht hz hs he r₀ w]
    exact w
  · intro r₁
    rw [← price_eq hd ht hz hs he l r₁]
    exact l

end
end Erdos366.GuardShift
