import SK222Edges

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


open Erdos366.Skeleton.ShortRows Chebyshev

/-- Upper bound by enlarged exits from each cell. -/
theorem exitsBound222 (D : Mesh) {ρ s : ℝ} (hs : 0 < s) (hρ : 1 < ρ) :
    (∑ m ∈ Finset.range D.N, (order221 D m : ℝ) *
      ∑ p ∈ edges222 D s ρ m, Real.log p.val) / s ≤
    ∑ m ∈ Finset.range D.N, (order221 D m : ℝ) *
      (θ ((ρ^2/D.z (m+1))*s) / s - θ ((1/D.z (m+1))*s) / s) := by
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun m hm => ?_
  have hn := Finset.mem_range.mp hm
  have hb := bandPos183 D hn
  rw [mul_div_assoc,← sub_div]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply div_le_div_of_nonneg_right _ hs.le
  refine thetaIoc222 _ (mul_pos (div_pos one_pos hb) hs).le ?_ (edgeRange222 D hs hρ hn)
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (one_le_pow₀ hρ.le) hb.le) hs.le

/-- For a fixed band ratio first let its scale go to infinity.
The limiting upper bound vanishes as the ratio approaches one. -/
theorem exit222 (D : Mesh) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a, ∀ᶠ j : ℕ in atTop,
      let ρ := Real.exp δ
      let s := ρ^j
      (∑ m ∈ Finset.range D.N, (order221 D m : ℝ) *
        ∑ p ∈ edges222 D s ρ m, Real.log p.val) ≤ s*ε := by
  let B : ℝ → ℝ := fun δ => ∑ m ∈ Finset.range D.N, (order221 D m : ℝ) *
    ((Real.exp δ)^2/D.z (m+1) - 1/D.z (m+1))
  have hC : Continuous B := by
    unfold B
    apply continuous_finsetSum
    intro m _
    exact continuous_const.mul (((Real.continuous_exp.pow 2).div_const _).sub continuous_const)
  have h₀ : B 0 < ε := by simpa [B] using hε
  obtain ⟨a,ha,h⟩ := Metric.eventually_nhds_iff.mp
    ((hC.tendsto 0).eventually (gt_mem_nhds h₀))
  refine ⟨a,ha,fun δ hδ => ?_⟩
  have hb : B δ < ε := h (by simpa only [Real.dist_eq,sub_zero,abs_of_pos hδ.1] using hδ.2)
  let ρ := Real.exp δ
  have hρ : 1 < ρ := Real.one_lt_exp_iff.mpr hδ.1
  have hρ₀ := zero_lt_one.trans hρ
  have ht : Tendsto (fun j : ℕ => ∑ m ∈ Finset.range D.N, (order221 D m : ℝ) *
      (θ ((ρ^2/D.z (m+1))*ρ^j) / ρ^j - θ ((1/D.z (m+1))*ρ^j) / ρ^j))
      atTop (𝓝 (B δ)) := by
    unfold B
    apply tendsto_finsetSum
    intro m hm
    have hp := bandPos183 D (Finset.mem_range.mp hm)
    exact ((thetaScale200 hρ (div_pos (pow_pos hρ₀ 2) hp)).sub
      (thetaScale200 hρ (div_pos one_pos hp))).const_mul _
  filter_upwards [ht.eventually (gt_mem_nhds hb)] with j hj
  have hs := pow_pos hρ₀ j
  exact ((div_le_iff₀ hs).mp ((exitsBound222 D hs hρ).trans hj.le)).trans_eq (mul_comm _ _)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.exitsBound222
#print axioms Erdos366.Skeleton.Neutral.exit222
