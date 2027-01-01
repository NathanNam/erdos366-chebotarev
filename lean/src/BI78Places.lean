import BI78Recover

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
open Erdos366.BaseChange Erdos366.SharedEval
open Erdos366.ReplaceGate Erdos366.SiteGate
variable {α : Type} {u : Ultrafilter α} {T : Series u}
variable {V : Type} [Fintype V] {F : V → Type} [∀ v, Field (F v)] [∀ v, Finite (F v)]
    {J : Sector} {n : V → ℕ} {S : Shape} {d h : ℝ}

abbrev Slot (n : V → ℕ) := Σ v, Fin (n v)

abbrev Domain (z : ∀ v, Input T (F v) J (n v)) (i : α) := ∀ v, (z v).P i

def product (z : ∀ v, Input T (F v) J (n v)) : Ctx T (Domain z) :=
  Ctx.pi (C := fun v => (z v).P) fun v => (z v).ctx

def coefficientAt (z : ∀ v, Input T (F v) J (n v)) (k : Slot n) (i : α)
    (w : Domain z i) : F k.1 :=
  (z k.1).val i (w k.1) k.2

abbrev Values (F : V → Type) (n : V → ℕ) := (k : Slot n) → F k.1

def combinedAt (z : ∀ v, Input T (F v) J (n v)) (i : α)
    (w : Domain z i) : Values F n := fun k => coefficientAt z k i w

theorem place_sum (z : ∀ v, Input T (F v) J (n v)) (h : ℝ) :
    charge (product z) (combinedAt z) h =
      ∑ v, charge (z v).ctx (z v).val h := by
  refine (recode (product z) h (y := fun i (w : Domain z i) v => (z v).val i (w v)) ?_).trans
    (factors (C := fun v => (z v).P) (X := fun v _ => Vec (n v) (F v))
      (fun v => (z v).ctx) (fun v => (z v).val) h)
  intro i a b
  constructor
  · intro e
    funext v k
    exact congrFun e ⟨v,k⟩
  · intro e
    funext k
    exact congrFun (congrFun e k.1) k.2

end
end Erdos366.VectorGate
