import BI78Local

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

/-- Both unnormalized bounds and an actual real representative for the
joint price. The list can interleave different places and repeat entries. -/
def Bounds (S : Shape) (d : ℝ) (z : ∀ v, Input T (F v) J (n v)) :=
  ∀ (h m : ℝ), 0 ≤ h → 0 < m → (∀ v, m ≤ n v) →
    ∃ y : ℝ, (∀ l : List (Slot n), (∀ a, a ∈ l) →
      bill z l h = Asymptotic.const u y) ∧
      charge (product z) (combinedAt z) h = Asymptotic.const u y ∧
      h * J.mass * (1-rate S d m) * size F n ≤ y ∧ y ≤ h * J.mass * size F n

theorem joint_bounds (cv : ∀ v, Convolution T S d J (n v))
    (hc : 0 ≤ constant (reach (levels S)) (levels S))
    (rz : Realized S d z) : Bounds S d z := by
  intro h m hh hm hn
  choose y e u₁ u₂ using place_bounds cv hc rz hm hn hh
  have p : ∑ v, charge (z v).ctx (z v).val h = Asymptotic.const u (∑ v, y v) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun v _ => e v
  refine ⟨∑ v, y v,fun l hl => (total_bill z l hl h).trans p,(place_sum z h).trans p,?_⟩
  exact sum_limits (x := fun v => (n v:ℝ) * Real.log (Nat.card (F v)))
    (fun v => ⟨u₁ v,u₂ v⟩)

end
end Erdos366.VectorGate
