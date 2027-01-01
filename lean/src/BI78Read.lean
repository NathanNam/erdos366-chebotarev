import BI78Exchange

namespace Erdos366.VectorGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.TapPrice Erdos366.SharedEval
open Erdos366.ReplaceGate Erdos366.SiteGate
variable {α : Type} {u : Ultrafilter α} {T : Series u}
variable {P Q : α → Type} [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {Γ : Ctx T Q} {j : ∀ i, Q i → P i}
    {B : Type} {X : B → α → Type}
    [∀ k i, Finite (X k i)] [∀ k i, AddCommGroup (X k i)]
    {h : ℝ}

variable [Finite B]

/-- Full coverage allows arbitrary order and repeated requests. -/
theorem coordinates (T : Series u) (x : ∀ k i, P i → X k i) (l : List B)
    (cover : ∀ k, k ∈ l) (h : ℝ) (Γ : Ctx T Q) (j : ∀ i, Q i → P i) :
    sequential (asks T x l (fun _ => h)) Γ j =
      Erdos366.ReplaceGate.charge (X := fun i => ∀ k, X k i) Γ (fun i w k => x k i (j i w)) h := by
  let c := ticket T (G := fun i => ∀ k, X k i) (fun i w k => x k i w) h
  have e : Complete (asks T x l (fun _ => h)) c := by
    intro D _ _ Δ f
    simp only [asks, List.forall_mem_map, c, ticket, Function.comp_def, Ctx.supplies_tap]
    refine Iff.trans ?_ (Ctx.supplies_tap (X := fun i => ∀ k, X k i)).symm
    refine Iff.trans ?_ (Ctx.at_pi (X := X) (x := fun i w k => x k i (f i w))).symm
    exact ⟨fun z k => z k (cover k),fun z k _ => z k⟩
  exact complete_price e Γ j
end
end Erdos366.VectorGate
