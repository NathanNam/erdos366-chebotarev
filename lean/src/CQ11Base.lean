import CP11Produce
import CP11Final
import BF79System
namespace Erdos366.BillIdentity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6200
open scoped Classical
open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw ProbeRequest)
open Erdos366.BaseChange Erdos366.FreshGate Erdos366.ReadingGate Erdos366.JointCost
open Erdos366.TapPrice Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.DualGate
open Erdos366.LeafScale Erdos366.ShadowGate Erdos366.RemovalGate Erdos366.SplitDigits
open Erdos366.ReturnGate Erdos366.LinearGate
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {Γ : Ctx T Q} {j : ∀ i, Q i → P i} {A : ∀ i, Env (P i)}

/-- The upstream raw demand uses the original port, body and seed sector. -/
def asDemand {P : α → Type} (q : Request T P) : ProbeRequest T P :=
  ⟨q.R,q.probe,q.port⟩

/-- A simultaneous reading, formed without costs or attachments. -/
def readList (A : ∀ i, Env (P i)) : List (Request T P) → Read T A
  | [] => ⊥
  | q :: tail => Internal.Read.mk A (asDemand q) ⊔ readList A tail

theorem read_append (A : ∀ i, Env (P i)) (l r : List (Request T P)) :
    readList A (l ++ r) = readList A l ⊔ readList A r := by
  induction l with
  | nil => simp [readList]
  | cons a l ih => rw [List.cons_append,readList,readList,ih]; exact (sup_assoc _ _ _).symm

/-- Evaluate only on a genuine assignment. The port of each later window
is pulled back by projection, so it never depends on previous seed choices. -/
theorem read_sequential (hx : Γ.Assigns A j) (l : List (Request T P)) :
    Γ.eval (readList A l) j = sequential l Γ j := by
  induction l generalizing Q with
  | nil => exact Ctx.eval_bot hx
  | cons a l ih =>
    rw [readList,sequential]
    have e := Ctx.eval_mk_sup hx (asDemand a) (readList A l)
    rw [ih (hx.ext (Γ.request_ext (asDemand a) j))] at e
    exact e

theorem joint_price (A : ∀ i, Env (P i)) (l : List (Request T P)) :
    (readList A l).cost = sequential l (Ctx.base T A) (fun _ => id) :=
  read_sequential (Ctx.assigns_base T A) l

/-- Realize an arbitrary preceding reading using its own canonical demand.
Subtract its joint price only once. -/
theorem after_background (B : Read T A) (l : List (Request T P)) :
    let C := Ctx.base T A
    let Δ := C.request (Internal.Read.rep B) (fun _ => id)
    sequential l Δ (fun _ => Prod.fst) =
      (B ⊔ readList A l).cost - B.cost := by
  intro C Δ
  have hx := Ctx.assigns_base T A
  have e := Ctx.eval_sup hx B (readList A l)
  rw [read_sequential (hx.ext (C.request_ext (Internal.Read.rep B) (fun _ => id)))] at e
  exact eq_sub_of_add_eq' e.symm

end
end Erdos366.BillIdentity
