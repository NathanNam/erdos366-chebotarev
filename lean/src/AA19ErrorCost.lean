import AA19Profile
import AA19Cost

namespace Erdos366.Cells
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set MeasureTheory
open OAI.NumberTheory.Beal.Profile Erdos366.Sep
open scoped Classical
variable {p : Nat.Primes} {β γ : Type}
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost
open Erdos366.Columns Erdos366.Diagonal Erdos366.Bands Erdos366.Flag

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {m : ℕ}

theorem dist_lower_grid {x y ε : ℝ} (h : x ≤ y) (h' : y ≤ x + ε) :
    dist x y ≤ ε := by
  rw [Real.dist_eq,abs_sub_le_iff]
  constructor <;> linarith

/-- The model and all flag coordinates use the same mesh. Their product
metric contributes only one copy of the sum of orders. -/
theorem error_cost {ι : Type} [Fintype ι] (τ : ι → Layer.Slot p E) (q : ι → ℕ)
    (a : ι → Fin m → 𝓞 E) (P : ℕ) (F : Coordinates p E m)
    (t : Fin m → Tilt p) (x : Tilt p) (hx : x ≠ 0) (ht : ∀ j, t j ≠ 0)
    {ε : ℝ} (hε : 0 < ε) (d : Fin m → ℝ) (X : ℝ)
    (h : nu p x ≤ X ∧ X ≤ nu p x + ε ∧ ∀ j, nu p (t j) ≤ d j ∧ d j ≤ nu p (t j) + ε) :
    |finiteCost τ q P (rowsOver p a) F t x - realCost τ q P a F d X| ≤
      ε * ∑ i, (q i:ℝ) := by
  have hd : dist ((fun j => nu p (t j)),nu p x) (d,X) ≤ ε := by
    rw [Prod.dist_eq]
    exact max_le ((dist_pi_le_iff hε.le).mpr fun j =>
      dist_lower_grid (h.2.2 j).1 (h.2.2 j).2) (dist_lower_grid h.1 h.2.1)
  have hq : 0 ≤ orderSum q := by unfold orderSum; positivity
  rw [← realExact τ q P a F t x ht hx,← Real.dist_eq,mul_comm]
  have hh := (realLipschitz τ q P a F).dist_le_mul ((fun j => nu p (t j)),nu p x) (d,X)
  rw [Real.coe_toNNReal _ hq] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hd hq)

end
end Erdos366.Cells
