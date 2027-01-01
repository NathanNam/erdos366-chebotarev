import CK11Final
namespace Erdos366.DigitPrice
open Erdos366.MixedGate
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
open Erdos366.RemovalGate Erdos366.DualGate

variable {α : Type} {u : Ultrafilter α} (T : Series u)

/-- Begin with the entire letter tapped at zero and add one ordinary
tap on the same letter. This is the charge used in the mixed list. -/
def raised {X : Type} [Finite X] [Nonempty X] (A : Env X) (h : ℝ) :=
  (Ctx.base T (X := fun _ => X) (fun _ => A)).more
    (fun i => Body.tap (T.lab i) (up h) id)

theorem raised_pi {β : Type} [Fintype β] {X : β → Type}
    [∀ n, Finite (X n)] [∀ n, Nonempty (X n)]
    (A : ∀ n, Env (X n)) (h : ℝ) :
    (raised T (Env.pi A) h).price = ∑ n, (raised T (A n) h).price := by
  rw [← Ctx.price_pi (C := fun n _ => X n)]
  apply congrArg Ctx.price
  apply Ctx.ext
  · rfl
  funext i
  simp only [raised,Ctx.pi_b,Ctx.more_b,Ctx.base_b,Body.comap_add,Body.comap_tap,
    Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (Internal.tap_pi (T.lab i) (Y := X) 0 id)
    (Internal.tap_pi (T.lab i) (Y := X) (up h) id)

theorem raised_atom (J : Sector) (X : Type) [Fintype X] [Nonempty X]
    {h : ℝ} (hh : 0 ≤ h) :
    (raised T (Env.atom J X) h).price =
      Asymptotic.const u (J.mass * h * Real.log (Fintype.card X)) := by
  unfold Ctx.price
  rw [← Asymptotic.mk_const]
  apply Asymptotic.mk_congr
  filter_upwards with i
  change (Body.tap (T.lab i) 0 (@id X) + Body.tap (T.lab i) (up h) id).cost (Env.atom J X) = _
  rw [add_comm,← Body.taps_singleton,← Body.taps_singleton _ 0,
    ← Body.taps_union,Finset.singleton_union,Costs.cost_atom _ _ _ (Finset.insert_nonempty ..)]
  simp [Sector.w_pair,hh,Nat.card_eq_fintype_card]

end
end Erdos366.DigitPrice
