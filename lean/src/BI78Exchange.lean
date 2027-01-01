import BI78Batch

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

/-- A list and a single reading are interchangeable if, after every
substitution, they supply the same information. -/
def Complete (l : List (Request T P)) (c : Request T P) :=
  ∀ {Q : α → Type} [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    (Γ : Ctx T Q) (j : ∀ i, Q i → P i),
    (∀ a ∈ l, Γ.Supplies a.probe (fun i => a.port i ∘ j i)) ↔
      Γ.Supplies c.probe (fun i => c.port i ∘ j i)

theorem complete_price {l : List (Request T P)} {c : Request T P}
    (e : Complete l c) (Γ : Ctx T Q) (j : ∀ i, Q i → P i) :
    sequential l Γ j = Γ.inc c.probe (fun i => c.port i ∘ j i) := by
  by_cases k : l = []
  · subst l
    exact ((e Γ j).mp (by simp)).inc.symm
  obtain ⟨b,hb⟩ := collect l k
  rw [(hb Γ j).1]
  have m := ((e _ (fun i => j i ∘ Prod.fst)).mp ((hb _ _).2.mp
    (Γ.supplies_att b.probe (fun i => b.port i ∘ j i)))).inc
  have n := ((hb _ (fun i => j i ∘ Prod.fst)).2.mpr ((e _ _).mpr
    (Γ.supplies_att c.probe (fun i => c.port i ∘ j i)))).inc
  exact (add_zero _).symm.trans ((congrArg (_ + ·) m.symm).trans
    ((Γ.inc_swap b.probe c.probe (fun i => b.port i ∘ j i)
      (fun i => c.port i ∘ j i)).trans ((congrArg (_ + ·) n).trans (add_zero _))))

end
end Erdos366.VectorGate
