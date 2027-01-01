import BI78Places
import BI78Read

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
open Erdos366.FreshGate (ambient)
variable {V : Type} [Fintype V] {F : V → Type} [∀ v, Field (F v)] [∀ v, Finite (F v)]
    {J : Sector} {n : V → ℕ} {S : Shape} {d h : ℝ}
    {t : ∀ v, Layout ambient J (n v)}
    {z : ∀ v, Input T (F v) J (n v)}

def bill (z : ∀ v, Input T (F v) J (n v)) (l : List (Slot n)) (h : ℝ) :=
  sequential (asks T (F := fun k _ => F k.1) (coefficientAt z) l (fun _ => h))
    (product z) (fun _ => id)

/-- Flatten the array without separating dependent coordinates. -/
theorem total_bill (z : ∀ v, Input T (F v) J (n v)) (l : List (Slot n))
    (full : ∀ a, a ∈ l) (h : ℝ) :
    bill z l h = ∑ v, charge (z v).ctx (z v).val h := by
  have e : bill z l h = charge (product z) (combinedAt z) h :=
    coordinates T (X := fun (k : Slot n) _ => F k.1) (coefficientAt z)
      l full h (product z) (fun _ => id)
  exact e.trans (place_sum z h)

end
end Erdos366.VectorGate
