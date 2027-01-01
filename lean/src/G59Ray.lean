import G59Scale
import C5Endpoints

namespace Erdos366.ConeBridge
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Beal.Gauss
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Empirical
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {I K X : Type} [Field K] {v : AbsoluteValue K ℝ} {Z : I → Type} {F : I → Finset Plane}

open scoped RealInnerProductSpace
open Erdos366.Prices.Cone

def boundary (C : I → ProperCone ℝ Plane) (i : I) := squareEnds (C i)

def ray (e : Plane) (n : ℕ) : Plane := ((n : ℝ) / squareRadius e) • -e

theorem ray_escape {e : Plane} (he : e ≠ 0) :
    Tendsto (fun n => dist (ray e n) 0) atTop atTop := by
  have hp := squareRadius_pos he
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h := (ht.atTop_mul_const (inv_pos.mpr hp)).atTop_mul_const (norm_pos_iff.mpr he)
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [dist_zero_right,ray,norm_smul,norm_neg,
    div_eq_mul_inv,Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (inv_pos.mpr hp).le)]

theorem ray_hull {C : I → ProperCone ℝ Plane} {e : Plane} (he : e ≠ 0)
    (hv : ∀ i, ∀ z ∈ C i, ‖z‖ = 1 → 0 ≤ ⟪z, e⟫) (n : ℕ) (hn : 0 < n) (i : I) :
    ray e n ∈ convexHull ℝ (scaled (boundary C) n i : Set Plane) := by
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold scaled boundary
  rw [squareEnds_scaled (C i) hp]
  exact rearEndpoints_vertical hp he (hv i)

end
end Erdos366.ConeBridge
