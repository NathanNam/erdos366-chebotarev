import SK183Grid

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Erdos366.Skeleton.ShortRows
variable (D : Mesh) (i : S)

omit [IsGalois ℚ E] in
theorem mainLimit183 (hD : partition d D) :
    Tendsto (fun δ => main183 d D i (Real.exp δ)) (𝓝 0) (𝓝 (delta d (some i))) := by
  have hc : Continuous (fun δ => main183 d D i (Real.exp δ)) := by
    unfold main183
    apply Continuous.div_const
    apply continuous_finsetSum
    intro g _
    apply continuous_finsetSum
    intro m _
    exact continuous_const.mul (continuous_const.sub (Real.continuous_exp.div_const _))
  simpa only [Real.exp_zero, meshMass183 d D i hD] using hc.tendsto 0

omit [IsGalois ℚ E] in
theorem mainMargin183 (hD : partition d D) {η : ℝ} (hη : 0 < η) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Set.Ioo 0 δ₀,
      delta d (some i) - η/3 < main183 d D i (Real.exp δ) := by
  have h := (mainLimit183 d D i hD).eventually
    (lt_mem_nhds (show delta d (some i) - η/3 < delta d (some i) by linarith))
  obtain ⟨δ₀,h₀,hh⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨δ₀,h₀,fun δ hδ => hh ?_⟩
  simpa only [Real.dist_eq,sub_zero,abs_of_pos hδ.1] using hδ.2

theorem eventuallyMargin183 {ρ η D m C : ℝ} (hρ : 1 < ρ) (hη : 0 < η)
    (hm : D - η/3 < m) {f : ℕ → ℝ}
    (hf : ∀ᶠ j : ℕ in atTop, m - η/3 ≤ f j / ρ^j) :
    ∀ᶠ j : ℕ in atTop, C < ρ^j * (-D + η) + f j := by
  filter_upwards [hf, (tendsto_pow_atTop_atTop_of_one_lt hρ).eventually
    (eventually_gt_atTop (C / (η/3)))] with j hj hlarge
  have hp := pow_pos (zero_lt_one.trans hρ) j
  have hd := (le_div_iff₀ hp).mp hj
  have hc := (div_lt_iff₀ (show 0 < η/3 by linarith)).mp hlarge
  linarith only [hd,hc,mul_lt_mul_of_pos_right hm hp]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.mainLimit183
#print axioms Erdos366.Skeleton.Neutral.mainMargin183
#print axioms Erdos366.Skeleton.Neutral.eventuallyMargin183
