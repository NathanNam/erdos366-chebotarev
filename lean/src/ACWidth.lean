import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Convex
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Prices.tex, lines 156–165. Support integral in the original normalization. -/

namespace Erdos366.Prices
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

def circleWidth (s : Finset Plane) : ℝ :=
  if hs : s.Nonempty then
    (1/2) * ∫ θ in (0:ℝ)..2*π, s.sup' hs (fun x => Real.cos θ * x 0 + Real.sin θ * x 1)
  else 0

def projection (x : Plane) (θ : ℝ) := Real.cos θ * x 0 + Real.sin θ * x 1

theorem continuous_projection (x : Plane) : Continuous (projection x) :=
  (Real.continuous_cos.mul continuous_const).add (Real.continuous_sin.mul continuous_const)

theorem integral_projection (x : Plane) : (∫ θ in (0:ℝ)..2*π, projection x θ) = 0 := by
  simp only [projection]
  have hc : Continuous (fun θ => Real.cos θ * x 0) := Real.continuous_cos.mul continuous_const
  have hs : Continuous (fun θ => Real.sin θ * x 1) := Real.continuous_sin.mul continuous_const
  rw [intervalIntegral.integral_add (hc.intervalIntegrable ..) (hs.intervalIntegrable ..),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    integral_cos, integral_sin]
  simp

theorem circleWidth_nonneg (s : Finset Plane) : 0 ≤ circleWidth s := by
  unfold circleWidth
  split
  next hs =>
    obtain ⟨x,hx⟩ := hs
    have h : Continuous (fun θ => s.sup' (show s.Nonempty from ⟨x,hx⟩) (fun y => projection y θ)) :=
      Continuous.finset_sup'_apply _ (fun y _ => continuous_projection y)
    apply mul_nonneg (by norm_num)
    refine (integral_projection x).symm.le.trans ?_
    exact intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by linarith [Real.pi_pos] : (0:ℝ) ≤ 2*π)
      ((continuous_projection x).intervalIntegrable ..) (h.intervalIntegrable ..)
      (fun θ _ => Finset.le_sup' (fun y => projection y θ) hx)
  · exact le_rfl

theorem circleWidth_singleton (x : Plane) : circleWidth {x} = 0 := by
  rw [circleWidth, dite_eq_left (Finset.singleton_nonempty x)]
  simp only [Finset.sup'_singleton]
  change 1/2 * (∫ θ in (0:ℝ)..2*π, projection x θ) = _
  rw [integral_projection, mul_zero]

/-- Positive part of a cosine, integrated over a full period with any phase. -/
theorem integral_pos_cos (φ : ℝ) :
    (∫ θ in (0:ℝ)..2*π, max (Real.cos (θ-φ)) 0) = 2 := by
  let f (u : ℝ) := max (Real.cos u) 0
  have hc : Continuous f := Real.continuous_cos.max continuous_const
  have hp : Function.Periodic f (2*π) := by
    intro u
    simp only [f, Real.cos_add_two_pi]
  have h₁ : (∫ u in -(π/2)..π/2, f u) = (∫ u in -(π/2)..π/2, Real.cos u) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : -(π/2) ≤ π/2)]
    intro u hu
    exact max_eq_left (Real.cos_nonneg_of_mem_Icc hu)
  have h₂ : (∫ u in π/2..π + π/2, f u) = (∫ _u in π/2..π + π/2, (0:ℝ)) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : π/2 ≤ π + π/2)]
    intro u hu
    exact max_eq_right (Real.cos_nonpos_of_pi_div_two_le_of_le hu.1 hu.2)
  change (∫ θ in (0:ℝ)..2*π, f (θ-φ)) = _
  rw [intervalIntegral.integral_comp_sub_right,
    show 2 * π - φ = (0:ℝ) - φ + 2*π by ring, hp.intervalIntegral_add_eq _ (-(π/2)),
    show -(π/2) + 2 * π = π + π/2 by ring,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ (π/2)) (hc.intervalIntegrable ..), h₁, h₂, integral_cos]
  simp
  norm_num

/-- Polar coordinates for a real linear combination of cosine and sine.
The complex argument convention includes the zero vector. -/
theorem projection_cos (x : Plane) :
    ∃ φ : ℝ, ∀ θ : ℝ, projection x θ = ‖x‖ * Real.cos (θ-φ) := by
  let z : ℂ := ⟨x 0, x 1⟩
  have hz : ‖z‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    simp only [z, sq]
  refine ⟨z.arg, fun θ => ?_⟩
  rw [← hz, Real.cos_sub, mul_add, mul_left_comm _ (Real.cos θ),
    mul_left_comm _ (Real.sin θ), Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
  rfl

theorem integral_pos_projection (x : Plane) :
    (∫ θ in (0:ℝ)..2*π, max (projection x θ) 0) = 2 * ‖x‖ := by
  obtain ⟨φ,hφ⟩ := projection_cos x
  have he (θ : ℝ) : max (projection x θ) 0 = ‖x‖ * max (Real.cos (θ-φ)) 0 := by
    rw [hφ, mul_max_of_nonneg _ _ (norm_nonneg _), mul_zero]
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, integral_pos_cos, mul_comm]

theorem circleWidth_pair (x y : Plane) : circleWidth {x,y} = dist x y := by
  rw [circleWidth, dite_eq_left (Finset.insert_nonempty x {y})]
  simp only [Finset.sup'_insert (Finset.singleton_nonempty y), Finset.sup'_singleton]
  change 1/2 * (∫ θ in (0:ℝ)..2*π, max (projection x θ) (projection y θ)) = _
  have he (θ : ℝ) : max (projection x θ) (projection y θ) =
      max (projection (x-y) θ) 0 + projection y θ := by
    have h : projection (x-y) θ = projection x θ - projection y θ := by
      simp only [projection, PiLp.sub_apply]
      ring
    rw [h, ← sub_eq_iff_eq_add, ← max_sub_sub_right, sub_self]
  have hc : Continuous (fun θ => max (projection (x-y) θ) 0) :=
    (continuous_projection _).max continuous_const
  simp_rw [he]
  rw [intervalIntegral.integral_add (hc.intervalIntegrable ..)
    ((continuous_projection y).intervalIntegrable ..),
    integral_pos_projection, integral_projection, dist_eq_norm]
  ring

end
end Erdos366.Prices
