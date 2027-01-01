import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Instances.Real.Lemmas

namespace Erdos366.Prices.Laws
open Filter Topology
set_option autoImplicit false

/-- A nonnegative concave function on the open positive ray is nondecreasing,
while its ratio to the argument is nonincreasing. Neither a value nor
continuity at the origin is required. -/
theorem concave_rates {f : ℝ → ℝ} (hc : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) f)
    (hn : ∀ t, 0 < t → 0 ≤ f t) :
    MonotoneOn f (Set.Ioi 0) ∧ AntitoneOn (fun t => f t / t) (Set.Ioi 0) := by
  constructor
  · intro u hu v hv huv
    rcases huv.eq_or_lt with rfl | h
    · exact le_rfl
    by_contra! hneg
    -- A negative secant forces strictly negative values sufficiently far right.
    let z := v + (f v * (v - u) + 1) / (f u - f v)
    have hvz : v < z := lt_add_of_pos_right _ (div_pos
      (add_pos_of_nonneg_of_pos (mul_nonneg (hn v hv) (sub_nonneg.mpr h.le)) one_pos)
      (sub_pos.mpr hneg))
    have hz : 0 < z := lt_trans hv hvz
    have he : (z - v) * (f u - f v) = f v * (v - u) + 1 := by
      rw [show z - v = _ from add_sub_cancel_left v _, div_mul_cancel₀ _ (sub_pos.mpr hneg).ne']
    have hs := (div_le_div_iff₀ (sub_pos.mpr hvz) (sub_pos.mpr h)).mp
      (hc.slope_anti_adjacent hu hz h hvz)
    linarith only [he,hs,mul_nonneg (hn z hz) (sub_nonneg.mpr h.le)]
  · intro u hu v hv huv
    rcases huv.eq_or_lt with rfl | h
    · exact le_rfl
    -- Interpolate on [e, v], discard the nonnegative endpoint term,
    -- and only then take e down to zero.
    have he : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hs : ∀ᶠ e : ℝ in 𝓝[>] 0, (u - e) * f v ≤ (v - e) * f u := by
      filter_upwards [self_mem_nhdsWithin, he.eventually (gt_mem_nhds hu)] with e he0 heu
      have h₁ := (div_le_div_iff₀ (sub_pos.mpr h) (sub_pos.mpr heu)).mp
        (hc.slope_anti_adjacent he0 hv heu h)
      linarith only [h₁,mul_nonneg (hn e he0) (sub_nonneg.mpr h.le)]
    have h₂ := le_of_tendsto_of_tendsto
      ((tendsto_const_nhds.sub he).mul_const (f v))
      ((tendsto_const_nhds.sub he).mul_const (f u)) hs
    apply (div_le_div_iff₀ hv hu).mpr
    linarith only [h₂]

end Erdos366.Prices.Laws
