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

/-- Independence at the level of places. Each local reading may be a
whole vector with dependent entries. -/
theorem factors [Fintype B] {C : B → α → Type}
    [∀ k i, Finite (C k i)] [∀ k i, Nonempty (C k i)]
    (g : ∀ k, Ctx T (C k)) (x : ∀ k i, C k i → X k i) (h : ℝ) :
    charge (Ctx.pi g) (fun i w k => x k i (w k)) h =
      ∑ k, charge (g k) (x k) h := by
  have e : (Ctx.pi g).more (fun i =>
      Body.tap (T.lab i) (up h) (fun w k => x k i (w k))) =
      Ctx.pi (fun k => (g k).more (fun i => Body.tap (T.lab i) (up h) (x k i))) := by
    refine Ctx.ext rfl ?_
    funext i
    simp only [Ctx.pi_b,Ctx.more_b,Body.comap_add,Body.comap_tap,Finset.sum_add_distrib]
    rw [Internal.tap_pi]
    rfl
  simp only [Erdos366.ReplaceGate.charge,Ctx.inc_tap,e,Ctx.price_pi,Finset.sum_sub_distrib]

end
end Erdos366.VectorGate
