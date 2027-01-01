import CD76Quote
namespace Erdos366.MixedGate
open Erdos366.Projection Erdos366.RegisterGate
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
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T D}
    {j : ∀ i, Q i → P i} {l : ∀ i, D i → Q i}
    {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {x y : ∀ i, P i → G i} {I J : Sector} {h a : ℝ}
variable {β : Type} {t : Tree β Unit} {R : Type} [Ring R]
    {B : Set R} {z : β → ∀ i, P i → R} {H : ℝ}

/-- A literal output, with matching in every finite ring and again
after any further extension. The range is fixed before the choices. -/
def Realized (Γ : Ctx T P) (I : Sector) (z : β → ∀ i, P i → R)
    (t : Tree β Unit) (H : ℝ) (B : Set R) (v : ∀ i, P i → R) : Prop :=
  Γ.Typed (rootSector t) (X := fun _ => R) v ∧
  Γ.At (X := fun _ => R) 0 v ∧ (∀ i a, v i a ∈ B) ∧
  ∀ {F : α → Type} [∀ i, Finite (F i)] [∀ i, Ring (F i)]
    (φ : ∀ i, R →+* F i) (h : ℝ), 0 ≤ h → h ≤ H →
    Matches Γ I (times F) (fun n i => φ i ∘ z n i) t h (fun i => φ i ∘ v i)

theorem Realized.keep {v : ∀ i, P i → R} (r : Realized Γ I z t H B v) (ex : Γ.Ext Δ j) :
    Realized Δ I (fun n i => z n i ∘ j i) t H B (fun i => v i ∘ j i) := by
  refine ⟨r.1.ext ex,r.2.1.ext ex,fun i a => r.2.2.1 i _,?_⟩
  intro F _ _ φ h ha hb
  exact matches_ext (r.2.2.2 φ h ha hb) ex

/-- One packet must work over extensions of the original context. Its
input hypotheses do not mention other packets, product tests or joint costs. -/
def Available (Γ : Ctx T P) (I : Sector) (z : β → ∀ i, P i → R)
    (t : Tree β Unit) (H : ℝ) (B : Set R) (e : Asymptotic u) : Prop :=
  (∀ {F : α → Type} [∀ i, Finite (F i)] [∀ i, Ring (F i)]
    (φ : ∀ i, R →+* F i), Stocks Γ (fun n i => φ i ∘ z n i) t) ∧
  ∀ {Q : α → Type} [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    (Δ : Ctx T Q) (j : ∀ i, Q i → P i), Γ.Ext Δ j →
    ∃ (D : α → Type) (_ : ∀ i, Finite (D i)) (_ : ∀ i, Nonempty (D i))
      (Ξ : Ctx T D) (l : ∀ i, D i → Q i) (v : ∀ i, D i → R),
      Δ.Ext Ξ l ∧ Margin Δ Ξ l e ∧
      Realized Ξ I (fun n i => z n i ∘ j i ∘ l i) t H B v

end
end Erdos366.MixedGate
