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
open Erdos366.BaseChange Erdos366.SharedEval
open Erdos366.ReplaceGate Erdos366.SiteGate
variable {α : Type} {u : Ultrafilter α} {T : Series u}

/-- Relative error when all lengths are bounded below by m. -/
def rate (S : Shape) (d m : ℝ) :=
  constant (reach (levels S)) (levels S) * ((Real.sqrt m)⁻¹ + d)

/-- The price need not come from the same field at different places. -/
def size {V : Type} [Fintype V] (F : V → Type) (n : V → ℕ) :=
  ∑ v, (n v:ℝ) * Real.log (Nat.card (F v))

theorem convert {S : Shape} {m h d a q y : ℝ} {n : ℕ}
    (hm : 0 < m) (hn : m ≤ n) (hh : 0 ≤ h) (ha : 0 ≤ a) (hq : 0 ≤ q)
    (hc : 0 ≤ constant (reach (levels S)) (levels S))
    (e : 0 ≤ h*a*q*n-y)
    (f : h*a*q*n-y ≤ constant (reach (levels S)) (levels S) * h*a*n*q*
      ((Real.sqrt (n:ℝ))⁻¹ + d)) :
    h*a*(1-rate S d m)*(n*q) ≤ y ∧ y ≤ h*a*(n*q) := by
  have w := Real.sqrt_le_sqrt hn
  have t := (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hm) w)
  simp only [one_div] at t
  have r := f.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left t d) (by positivity))
  unfold rate
  constructor <;> linarith only [e,r]

theorem sum_limits {V : Type} [Fintype V] {a b : ℝ} {x y : V → ℝ}
    (le : ∀ v, a * x v ≤ y v ∧ y v ≤ b * x v) :
    a * ∑ v, x v ≤ ∑ v, y v ∧ ∑ v, y v ≤ b * ∑ v, x v := by
  rw [Finset.mul_sum,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun v _ => (le v).1, Finset.sum_le_sum fun v _ => (le v).2⟩

end
end Erdos366.VectorGate
