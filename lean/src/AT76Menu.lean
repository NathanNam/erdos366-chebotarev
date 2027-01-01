import AT76Replay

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

/-- Entries are unrestricted old probes or root taps at heights at most h. -/
abbrev Menu (T : Series u) (P : α → Type) (h : ℝ) := List (Request T P ⊕ {a : ℝ // a ≤ h})

def bind (T : Series u) (j : ∀ i, Q i → P i) (x : ∀ i, Q i → G i) :
    Request T P ⊕ {a : ℝ // a ≤ h} → Request T Q
  | .inl b => ⟨b.R, b.probe, fun i => b.port i ∘ j i⟩
  | .inr a => ticket T x a.val

def bill (q : Menu T P h) (Δ : Ctx T Q) (j : ∀ i, Q i → P i) (x : ∀ i, Q i → G i) :=
  sequential (q.map (bind T j x)) Δ (fun _ => id)

omit [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] in
theorem reindex (q : Menu T P h) (j : ∀ i, Q i → P i) (x : ∀ i, Q i → G i)
    (Ξ : Ctx T D) (l : ∀ i, D i → Q i) :
    sequential (q.map (bind T j x)) Ξ l =
      bill q Ξ (fun i => j i ∘ l i) (fun i => x i ∘ l i) := by
  suffices aux : ∀ {E : α → Type} [∀ i, Finite (E i)] [∀ i, Nonempty (E i)]
      (Λ : Ctx T E) (r : ∀ i, E i → D i),
      sequential (q.map (bind T j x)) Λ (fun i => l i ∘ r i) =
      sequential (q.map (bind T (fun i => j i ∘ l i) (fun i => x i ∘ l i))) Λ r from
    aux Ξ (fun _ => id)
  induction q with
  | nil => intros; rfl
  | cons b q ih =>
    intro E _ _ Λ r
    rw [List.map_cons,List.map_cons,sequential,sequential]
    cases b with
    | inl b => exact congrArg (_ + ·) (ih (Λ.att b.probe
        (fun i => b.port i ∘ j i ∘ l i ∘ r i)) (fun i => r i ∘ Prod.fst))
    | inr a => exact congrArg (_ + ·) (ih (Λ.att (Raw.tap (fun _ => up a.val))
        (fun i => x i ∘ l i ∘ r i)) (fun i => r i ∘ Prod.fst))

omit [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] in
theorem exchange (q : Menu T P h) (j : ∀ i, Q i → P i) {x y : ∀ i, Q i → G i}
    (hx : (canonical Δ).At (up h) (port Δ x - port Δ y)) :
    bill q Δ j x = bill q Δ j y := by
  apply joint_price _ Δ.ext_refl
  induction q with
  | nil => exact .nil
  | cons b q ih =>
    apply List.Forall₂.cons _ ih
    cases b with
    | inl b => unfold EqualPrice; intros; rfl
    | inr a => exact substitute hx a.property

end
end Erdos366.TapPrice
