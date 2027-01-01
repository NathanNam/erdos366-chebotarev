import AU76Probe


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
    {G : α → Type} [∀ i, AddCommGroup (G i)]
    {x y : ∀ i, P i → G i} {I J : Sector} {h a : ℝ}

/-- Entries are unrestricted old probes or bounded probes on additive images of the root. -/
abbrev Schedule (T : Series u) (P G : α → Type) [∀ i, AddCommGroup (G i)] (J : Sector) (h : ℝ) := List (Request T P ⊕ Test T G J h)

def sendRequest (T : Series u) (j : ∀ i, Q i → P i) (x : ∀ i, Q i → G i) :
    Request T P ⊕ Test T G J h → Request T Q
  | .inl b => ⟨b.R, b.probe, fun i => b.port i ∘ j i⟩
  | .inr a => point a x

def joint (q : Schedule T P G J h) (Δ : Ctx T Q) (j : ∀ i, Q i → P i) (x : ∀ i, Q i → G i) :=
  sequential (q.map (sendRequest T j x)) Δ (fun _ => id)

omit [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] in
theorem reindex_joint (q : Schedule T P G J h) (j : ∀ i, Q i → P i) (x : ∀ i, Q i → G i)
    (Ξ : Ctx T D) (l : ∀ i, D i → Q i) :
    sequential (q.map (sendRequest T j x)) Ξ l =
      joint q Ξ (fun i => j i ∘ l i) (fun i => x i ∘ l i) := by
  suffices aux : ∀ {E : α → Type} [∀ i, Finite (E i)] [∀ i, Nonempty (E i)]
      (Λ : Ctx T E) (r : ∀ i, E i → D i),
      sequential (q.map (sendRequest T j x)) Λ (fun i => l i ∘ r i) =
      sequential (q.map (sendRequest T (fun i => j i ∘ l i) (fun i => x i ∘ l i))) Λ r from
    aux Ξ (fun _ => id)
  induction q with
  | nil => intros; rfl
  | cons b q ih =>
    intro E _ _ Λ r
    rw [List.map_cons,List.map_cons,sequential,sequential]
    cases b with
    | inl b => exact congrArg (_ + ·) (ih (Λ.att b.probe
        (fun i => b.port i ∘ j i ∘ l i ∘ r i)) (fun i => r i ∘ Prod.fst))
    | inr a => exact congrArg (_ + ·) (ih (Λ.att a.probe
        (fun i => a.ψ i ∘ x i ∘ l i ∘ r i)) (fun i => r i ∘ Prod.fst))

omit [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] in
theorem exchange_projected (q : Schedule T P G J h) (j : ∀ i, Q i → P i) {x y : ∀ i, Q i → G i}
    (tx : Δ.Typed J x) (ty : Δ.Typed J y)
    (hx : (canonical Δ).At (up h) (port Δ x - port Δ y)) :
    joint q Δ j x = joint q Δ j y := by
  apply joint_price _ Δ.ext_refl
  induction q with
  | nil => exact .nil
  | cons b q ih =>
    apply List.Forall₂.cons _ ih
    cases b with
    | inl b => unfold EqualPrice; intros; rfl
    | inr a => exact project_price a tx ty hx

end
end Erdos366.Projection
