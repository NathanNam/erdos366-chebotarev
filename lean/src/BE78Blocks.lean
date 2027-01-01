import BE78Project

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

abbrev Sheet (P R : α → Type) (L : Grid β) := ∀ i, P i → L.key → R i
abbrev Source (β : Type) (P R : α → Type) := β → ℕ → ∀ i, P i → R i

def table (k : ℕ) (m : β → ℕ) (x : Source β P R) (b : β) :
    Sheet P R (leafGrid k m b) := fun i p n => x b n.val i p

def pairUp (L M : Grid β) (x : Sheet P R L) (y : Sheet P R M) : Sheet P R (merge L M) :=
  fun i p => tensor L M (x i p) (y i p)

/-- An actual fragment at every internal node, at its own interval. -/
def Built (Γ : Ctx T P) (I : Sector) (k : ℕ) (m : β → ℕ) (x : Source β P R) :
    (r : Tree β δ) → Sheet P R (layout k m r) → Prop
  | .leaf _ b, y => y = table k m x b
  | .node J _ l r, y =>
    ∃ a b, Built Γ I k m x l a ∧ Built Γ I k m x r b ∧
      Follows Γ I J (pairUp (layout k m l) (layout k m r) a b) y

def pullX (x : Source β P R) (j : ∀ i, Q i → P i) : Source β Q R :=
  fun b n i => x b n i ∘ j i

theorem built_pull {m : β → ℕ} {x : Source β P R} {y : Sheet P R (layout k m r)}
    (b : Built Γ I k m x r y) (e : Γ.Ext Δ j) :
    Built Δ I k m (pullX x j) r (fun i => y i ∘ j i) := by
  induction r with
  | leaf B a =>
    change y = table k m x a at b
    subst y
    rfl
  | node J g l r il ir =>
    obtain ⟨a,b,ha,hb,hf⟩ := b
    exact ⟨_,_,il ha,ir hb,follows_pull hf e⟩

end
end Erdos366.ForestGate
