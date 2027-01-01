import AA19ErrorBand
import AA19ErrorCost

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

theorem gain_error_pair {x y z w ε Q R : ℝ}
    (hx : |x * Q * R - z| ≤ ε * Q * R) (hy : |y * R - w| ≤ ε * Q * R) :
    |(x * Q - y) * R - (z - w)| ≤ 2 * ε * (Q * R) := by
  rw [show (x * Q - y) * R - (z - w) = (x * Q * R - z) - (y * R - w) by ring]
  calc
    _ ≤ _ := abs_sub _ _
    _ ≤ ε * Q * R + ε * Q * R := add_le_add hx hy
    _ = _ := by ring

/-- Spectral 8064–8077. The two errors come from the linear term and the
truncated colength. The bound uses the aligned order integral, which
is independent of the choice of refinement. -/
theorem step_error [Fintype β] [Fintype γ] (A : Family p β) (c : ℝ → γ)
    (hc : ∀ y, MeasurableSet {u | c u = y})
    (g : β → Fontaine.Branch p E) (q : β → ℕ) (a : β → Fin m → 𝓞 E)
    (P : ℕ) (F : Coordinates p E m) (w : Fin m → ℝ) (H : ℝ)
    (t : Cell A true γ → Fin m → Tilt p) (x : Cell A true γ → Tilt p)
    (hx : ∀ i, x i ≠ 0) (ht : ∀ i j, t i j ≠ 0) (ε : ℝ) (hε : 0 < ε)
    (h : ∀ i u, u ∈ piece c i → nu p (x i) ≤ u*H ∧ u*H ≤ nu p (x i) + ε ∧
        ∀ j, nu p (t i j) ≤ u*w j ∧ u*w j ≤ nu p (t i j) + ε) :
    |totalStep A c g q a P F t x -
      (H * (∫ t in Ioi (0:ℝ), mass A q t / t) -
        ∫ u in base p, truncation A g q a F w P H u / u^2)| ≤ 2 * ε * weight A q := by
  rw [totalStep,linear_mass A true c hc q,(trunc_integral A true c g q a F w P H hc).2,
    weight_cells A c hc q,Finset.mul_sum _ _ H,Finset.mul_sum _ _ (2*ε),
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  have hb := band_piece hc i
  apply gain_error_pair
  · refine error_linear hb (by positivity) fun u hu => ?_
    rw [← Real.dist_eq]
    exact dist_lower_grid (h i u hu).1 (h i u hu).2.1
  · let τ := slot (γ := γ) A true g
    let Q := entries (γ := γ) A true q
    let B := entries (γ := γ) A true a
    refine error_band hb
      (fun u => realCost (τ i) (Q i) P (B i) F (fun j => u*w j) (u*H))
      (integrable_piece τ Q B F (piece c) w hb P H) (fun u hu => ?_)
    exact error_cost (τ i) (Q i) (B i) P F (t i) (x i) (hx i) (ht i)
      hε _ _ (h i u hu)

end
end Erdos366.Cells
