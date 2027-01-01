import BH79Finish

namespace Erdos366.VectorGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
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

/-- Keep both laws of the product request. The second law is needed in
contexts obtained after attaching a different reading. -/
def Collects (l : List (Request T P)) (b : Request T P) :=
  ∀ {Q : α → Type} [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    (Γ : Ctx T Q) (j : ∀ i, Q i → P i),
    sequential l Γ j = Γ.inc b.probe (fun i => b.port i ∘ j i) ∧
    (Γ.Supplies b.probe (fun i => b.port i ∘ j i) ↔
      ∀ a ∈ l, Γ.Supplies a.probe (fun i => a.port i ∘ j i))

theorem collect (l : List (Request T P)) (hl : l ≠ []) :
    ∃ b, Collects l b := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons a l ih =>
    by_cases e : l = []
    · subst l
      refine ⟨a,?_⟩
      intro Q _ _ Γ j
      simp [sequential]
    obtain ⟨b,hb⟩ := ih e
    refine ⟨together a b,?_⟩
    intro Q _ _ Γ j
    constructor
    · rw [sequential,(hb _ _).1]
      exact (Γ.inc_prod a.probe b.probe (fun i => a.port i ∘ j i)
        (fun i => b.port i ∘ j i)).symm
    · rw [List.forall_mem_cons,← (hb Γ j).2]
      exact Ctx.supplies_prod (P := a.probe) (Q := b.probe)
        (x := fun i => a.port i ∘ j i) (y := fun i => b.port i ∘ j i)

end
end Erdos366.VectorGate
