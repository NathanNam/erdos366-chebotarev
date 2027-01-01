import SK244End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


/-- Approach the ideal coupling from above along the rational line.
The strict slope gain persists on the full auxiliary disk, along with
any prescribed neighborhood condition at the ideal center. -/
theorem tube253 {a W L : ℝ} (ha : 0 < a) (hL : 0 < L) (hW : L < W)
    {P : ℂ → Prop} (hp : ∀ᶠ w in 𝓝 (1:ℂ), P w) :
    ∃ r : ℚ, 0 < r ∧ ∀ᶠ M : ℝ in atTop, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-M) →
      let w := (1-z)*(r:ℂ)/(a:ℂ)
      P w ∧ L*(‖w‖^2-1) < 2*W*(w.re-1) := by
  have ht : Tendsto (fun t : ℝ => ((t/a : ℝ) : ℂ)) (𝓝 a) (𝓝 1) := by
    have hc : Continuous (fun t : ℝ => ((t/a : ℝ) : ℂ)) := by fun_prop
    simpa only [div_self ha.ne', Complex.ofReal_one] using hc.tendsto a
  have h₁ : ∀ᶠ t : ℝ in 𝓝 a, t/a+1 < 2*W/L := by
    have hc : Continuous (fun t : ℝ => t/a+1) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by
      change a/a+1 < 2*W/L
      rw [div_self ha.ne']
      exact (lt_div_iff₀ hL).mpr (by linarith only [hW])))
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp ((ht.eventually hp.eventually_nhds).and h₁)
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (lt_add_of_pos_right a hδ)
  have hdist : dist (r:ℝ) a < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr)]
    linarith only [hr']
  obtain ⟨hp',hr₁⟩ := hd hdist
  have hu : 1 < (r:ℝ)/a := (one_lt_div ha).mpr hr
  have hu' : 0 < (r:ℝ)/a := zero_lt_one.trans hu
  let u : ℂ := (((r:ℝ)/a : ℝ) : ℂ)
  have hgain : L*(‖u‖^2-1) < 2*W*(u.re-1) := by
    rw [show ‖u‖ = (r:ℝ)/a by rw [show u = (((r:ℝ)/a:ℝ):ℂ) from rfl,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu']]
    change L*(((r:ℝ)/a)^2-1) < 2*W*((r:ℝ)/a-1)
    rw [show L*(((r:ℝ)/a)^2-1) = L*((r:ℝ)/a+1)*((r:ℝ)/a-1) by ring]
    exact mul_lt_mul_of_pos_right ((lt_div_iff₀' hL).mp hr₁) (sub_pos.mpr hu)
  have h₂ : ∀ᶠ w : ℂ in 𝓝 u, L*(‖w‖^2-1) < 2*W*(w.re-1) := by
    have hc : Continuous (fun w : ℂ => 2*W*(w.re-1)-L*(‖w‖^2-1)) := by fun_prop
    exact (hc.continuousAt.eventually (lt_mem_nhds (sub_pos.mpr hgain))).mono
      (fun _ h => sub_pos.mp h)
  have hz : Tendsto (fun z : ℂ => (1-z)*(r:ℂ)/(a:ℂ)) (𝓝 0) (𝓝 u) := by
    have hc : Continuous (fun z : ℂ => (1-z)*(r:ℂ)/(a:ℂ)) := by fun_prop
    simpa [u] using hc.tendsto 0
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp (hz.eventually (hp'.and h₂))
  refine ⟨r, by exact_mod_cast ha.trans hr, ?_⟩
  filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds hε)] with M hM
  exact fun z h => he (by rw [dist_zero_right]; exact h.trans_lt hM)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tube253
