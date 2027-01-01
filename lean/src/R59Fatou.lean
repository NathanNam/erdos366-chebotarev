import R59Scale

namespace Erdos366.Rear
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {A : Type*} [MeasurableSpace A] {μ : Measure A}
variable {u : ℕ → A → ℝ} {f : A → ℝ} {b : ℕ → ℝ} {c : ℝ}

theorem limit_regular (hi : ∀ n, Integrable (u n) μ)
    (hn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ u n x)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (f x)))
    (hb : Tendsto b atTop (𝓝 c)) (he : ∀ᶠ n in atTop, (∫ x, u n x ∂μ) ≤ b n) :
    Integrable f μ ∧ ∀ᵐ x ∂μ, 0 ≤ f x := by
  have hp : ∀ᵐ x ∂μ, 0 ≤ f x := by
    filter_upwards [hl,ae_all_iff.mpr hn] with x hx hx'
    exact ge_of_tendsto hx (Eventually.of_forall hx')
  refine ⟨⟨aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (hi n).aestronglyMeasurable) hl,(hasFiniteIntegral_iff_ofReal hp).mpr ?_⟩,hp⟩
  have hv := lintegral_liminf_le' (μ := μ) (u := atTop)
    (f := fun n x => ENNReal.ofReal (u n x)) (fun n => (hi n).aemeasurable.ennreal_ofReal)
  have hq : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) =
      ∫⁻ x, liminf (fun n => ENNReal.ofReal (u n x)) atTop ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hl] with x hx
    exact (ENNReal.tendsto_ofReal hx).liminf_eq.symm
  rw [hq]
  refine lt_of_le_of_lt hv (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := c)))
  refine le_trans (liminf_le_liminf ?_) (ENNReal.tendsto_ofReal hb).liminf_eq.le
  filter_upwards [he] with n hh
  rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (hn n)]
  exact ENNReal.ofReal_le_ofReal hh

theorem min_limit (hi : ∀ n, Integrable (u n) μ) (hn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ u n x)
    (hf : Integrable f μ) (hp : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => ∫ x, min (u n x) (f x) ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence f (fun n =>
    (hi n).aestronglyMeasurable.inf hf.aestronglyMeasurable) hf ?_ ?_
  · intro n
    filter_upwards [hn n,hp] with x hx hy
    rw [Real.norm_of_nonneg (le_min hx hy)]
    exact min_le_right _ _
  filter_upwards [hl] with x hx
  simpa only [min_self] using hx.min (tendsto_const_nhds (x := f x))

end
end Erdos366.Rear
