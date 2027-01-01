import B3Statement
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

namespace Erdos366.Prices.Cone
open OAI.NumberTheory.Transcendence.Tensor
open MeasureTheory Filter Topology
open scoped Classical Real
noncomputable section
set_option autoImplicit false

/-- Directions strictly opposite all rear sites. -/
def rearInterior (s : Finset Plane) : Set ℝ := {θ | ∀ x ∈ s, projection x θ < 0}

/-- The translation term, in the half-integral normalization of circleWidth. -/
def drift (s : Finset Plane) (u : Plane) : ℝ :=
  1/2 * ∫ θ in (0:ℝ)..2*π, (rearInterior s).indicator (projection u) θ

theorem measurableSet_rearInterior (s : Finset Plane) : MeasurableSet (rearInterior s) := by
  have e : rearInterior s = ⋂ x : s, {θ | projection x θ < 0} := by
    ext θ
    simp only [rearInterior, Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall]
  rw [e]
  exact MeasurableSet.iInter fun x => (isOpen_lt (continuous_projection x) continuous_const).measurableSet

private theorem integrable_drift (s : Finset Plane) (u : Plane) :
    IntervalIntegrable ((rearInterior s).indicator (projection u)) volume 0 (2*π) := by
  have hi := (continuous_projection u).intervalIntegrable (μ := volume) 0 (2*π)
  rw [intervalIntegrable_iff] at hi ⊢
  exact Integrable.indicator hi (measurableSet_rearInterior _)

private theorem proj_smul (a : ℝ) (x : Plane) (θ : ℝ) :
    projection (a • x) θ = a * projection x θ := by
  simp only [projection, PiLp.smul_apply, smul_eq_mul]
  ring

theorem drift_add (s : Finset Plane) (u v : Plane) :
    drift s (u + v) = drift s u + drift s v := by
  have h : projection (u + v) = fun θ => projection u θ + projection v θ := by
    funext θ
    simp only [projection, PiLp.add_apply]
    ring
  unfold drift
  rw [h, Set.indicator_add, intervalIntegral.integral_add (integrable_drift ..)
    (integrable_drift ..), mul_add]

theorem drift_smul (s : Finset Plane) (a : ℝ) (u : Plane) :
    drift s (a • u) = a * drift s u := by
  have h : (rearInterior s).indicator (projection (a • u)) =
      fun θ => a * (rearInterior s).indicator (projection u) θ := by
    funext θ
    by_cases h : θ ∈ rearInterior s
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, proj_smul]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
  unfold drift
  rw [h, intervalIntegral.integral_const_mul, mul_left_comm]

theorem drift_mix (s : Finset Plane) (a b : ℝ) (u v : Plane) :
    drift s (a • u + b • v) = a * drift s u + b * drift s v := by
  rw [drift_add, drift_smul, drift_smul]

variable {s : Finset Plane}

private theorem ae_projection_ne_zero {x : Plane} (hx : x ≠ 0) :
    ∀ᵐ θ : ℝ, projection x θ ≠ 0 := by
  obtain ⟨φ, hφ⟩ := projection_cos x
  have h : ∀ᵐ θ : ℝ, ∀ k : ℤ, θ ≠ (2 * k + 1) * π / 2 + φ := by
    apply ae_all_iff.mpr
    intro k
    simp [ae_iff]
  filter_upwards [h] with θ hθ
  rw [hφ]
  refine mul_ne_zero (norm_ne_zero_iff.mpr hx) ?_
  intro hc
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hc
  exact hθ k (sub_eq_iff_eq_add.mp hk)

/-- With no zero rear site, ties at support level zero are negligible. -/
theorem ae_rear_ne_zero (hs : s.Nonempty) (hn : 0 ∉ s) :
    ∀ᵐ θ : ℝ, suppDir s θ ≠ 0 := by
  have h : ∀ᵐ θ : ℝ, ∀ x : s, projection x θ ≠ 0 :=
    ae_all_iff.mpr fun x => ae_projection_ne_zero (fun hx => hn (hx ▸ x.property))
  filter_upwards [h] with θ hθ
  obtain ⟨x, hx, he⟩ := Finset.exists_mem_eq_sup' hs (fun x => projection x θ)
  rw [suppDir_eq hs, he]
  exact hθ ⟨x, hx⟩

private theorem supp_rear_insert (hs : s.Nonempty) (u : Plane) {R : ℝ} (hR : 0 ≤ R)
    (θ : ℝ) :
    suppDir (insert u (s.image fun x => R • x)) θ =
      max (projection u θ) (R * suppDir s θ) := by
  rw [suppDir_eq (Finset.insert_nonempty ..), Finset.sup'_insert (hs.image _), Finset.sup'_image,
    suppDir_eq hs, Finset.mul₀_sup' hR]
  simp only [Function.comp_def, proj_smul]

private def gap (s : Finset Plane) (u : Plane) (R θ : ℝ) : ℝ :=
  max (projection u θ) (R * suppDir s θ) - max 0 (R * suppDir s θ)

private theorem gap_lim (hs : s.Nonempty) (u : Plane) {θ : ℝ} (hne : suppDir s θ ≠ 0) :
    Tendsto (fun R => gap s u R θ) atTop
      (𝓝 ((rearInterior s).indicator (projection u) θ)) := by
  have h : θ ∈ rearInterior s ↔ suppDir s θ < 0 := by
    rw [suppDir_eq hs, Finset.sup'_lt_iff]
    rfl
  apply tendsto_const_nhds.congr'
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have he := tendsto_id.atTop_mul_const_of_neg hneg
    filter_upwards [he.eventually (eventually_le_atBot (projection u θ)),
      he.eventually (eventually_le_atBot 0)] with R hr hr'
    simp only [id_eq] at hr hr'
    rw [Set.indicator_of_mem (h.mpr hneg), gap, max_eq_left hr, max_eq_left hr', sub_zero]
  · have he := tendsto_id.atTop_mul_const hpos
    filter_upwards [he.eventually (eventually_ge_atTop (projection u θ)),
      he.eventually (eventually_ge_atTop 0)] with R hr hr'
    simp only [id_eq] at hr hr'
    rw [Set.indicator_of_notMem (mt h.mp hpos.not_gt), gap,
      max_eq_right hr, max_eq_right hr', sub_self]

private theorem width_difference (hs : s.Nonempty) (u : Plane) {R : ℝ} (hR : 0 ≤ R) :
    circleWidth (insert u (s.image fun x => R • x)) -
      circleWidth (insert 0 (s.image fun x => R • x)) =
    1/2 * ∫ θ in (0:ℝ)..2*π, gap s u R θ := by
  rw [circleWidth_eq, circleWidth_eq, ← mul_sub, ← intervalIntegral.integral_sub
    ((suppDir_continuous _).intervalIntegrable ..) ((suppDir_continuous _).intervalIntegrable ..)]
  refine congrArg _ (intervalIntegral.integral_congr fun θ _ => ?_)
  have hz : projection 0 θ = 0 := by simp [projection]
  rw [supp_rear_insert hs u hR, supp_rear_insert hs 0 hR, hz]
  rfl

/-- Translation drift for arbitrary nonzero rear sites. At almost every angle
the two maxima eventually choose the front site together or discard it together.
The absolute front projection bounds their difference for every radius. -/
theorem tendsto_drift (hs : s.Nonempty) (hn : 0 ∉ s) (u : Plane) :
    Tendsto (fun R : ℝ => circleWidth (insert u (s.image fun x => R • x)) -
      circleWidth (insert 0 (s.image fun x => R • x))) atTop (𝓝 (drift s u)) := by
  have h : Tendsto (fun R => ∫ θ in (0:ℝ)..2*π, gap s u R θ) atTop
      (𝓝 (∫ θ in (0:ℝ)..2*π, (rearInterior s).indicator (projection u) θ)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun θ => |projection u θ|) ?_ ?_
      ((continuous_projection u).abs.intervalIntegrable ..) ?_
    · refine Eventually.of_forall fun R => Continuous.aestronglyMeasurable ?_
      have hc : Continuous (fun θ => R * suppDir s θ) :=
        continuous_const.mul (suppDir_continuous s)
      exact ((continuous_projection u).max hc).sub (continuous_const.max hc)
    · refine Eventually.of_forall fun R => Eventually.of_forall fun θ _ => ?_
      rw [Real.norm_eq_abs]
      simpa only [gap, sub_zero] using
        abs_max_sub_max_le_abs (projection u θ) 0 (R * suppDir s θ)
    · exact (ae_rear_ne_zero hs hn).mono fun θ hθ _ => gap_lim hs u hθ
  exact (tendsto_const_nhds.mul h).congr'
    ((eventually_ge_atTop 0).mono fun _ hR => (width_difference hs u hR).symm)

#print axioms tendsto_drift
#print axioms drift_mix

end
end Erdos366.Prices.Cone
