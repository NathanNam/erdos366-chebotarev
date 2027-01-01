import AU76Separate

namespace Erdos366.Projection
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

variable {κ β : Type} [Finite κ] {F : κ → α → Type} [∀ l i, Finite (F l i)]
    [∀ l i, Ring (F l i)] {t : Tree β Unit}
    {w : ∀ i, P i → Fibre F i} {z : β → ∀ i, P i → Fibre F i}

/-- One request at a possibly repeated coordinate and a chosen lower level. -/
def select (T : Series u) (P : α → Type) (F : κ → α → Type)
    [∀ l i, Finite (F l i)] [∀ l i, Ring (F l i)] (J : Sector)
    (q : κ × {a : ℝ // a ≤ h}) : Request T P ⊕ Test T (Fibre F) J h :=
  .inr (readTap T J F q.1 q.2.property)

def literalRequest (T : Series u) (w : ∀ i, P i → Fibre F i)
    (q : κ × {a : ℝ // a ≤ h}) : Request T P := ticket T (coord q.1 w) q.2.val

omit [Finite κ] [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] in
theorem expand_taps (J : Sector) (q : List (κ × {a : ℝ // a ≤ h})) (j : ∀ i, Q i → P i)
    (w : ∀ i, Q i → Fibre F i) :
    joint (q.map (select T P F J)) Δ j w =
      sequential (q.map (literalRequest T w)) Δ (fun _ => id) := by
  unfold joint
  rw [List.map_map]
  rfl

/-- In this price neither the readings nor the evaluation witnesses
need a product-ring operation. -/
def TapList (Γ : Ctx T P) (I : Sector) (z : β → ∀ i, P i → Fibre F i)
    (t : Tree β Unit) (q : List (κ × {a : ℝ // a ≤ h})) (r : Asymptotic u) :=
  ∃ (Q : α → Type) (_ : ∀ i, Finite (Q i)) (_ : ∀ i, Nonempty (Q i))
    (Δ : Ctx T Q) (j : ∀ i, Q i → P i) (b : Asymptotic u) (v : ∀ i, Q i → Fibre F i),
    FreePath Γ Δ j b ∧ Together Δ I (pull z j) t v ∧
    r = sequential (q.map (literalRequest T v)) Δ (fun _ => id)

omit [Finite κ] in
theorem list_iff {q : List (κ × {a : ℝ // a ≤ h})} {r : Asymptotic u} :
    TapList Γ I z t q r ↔ Separate Γ I z t (q.map (select T P F (rootSector t))) r := by
  unfold TapList Separate
  simp only [expand_taps]

end
end Erdos366.Projection
