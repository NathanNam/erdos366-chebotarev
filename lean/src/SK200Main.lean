import SK200ThetaWeighted
import SK183Margin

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


def main200 (D : Mesh) (q : ℕ → ℕ) (ρ : ℝ) : ℝ :=
  ∑ m ∈ Finset.range D.N, (q m : ℝ) * (1/D.z m - ρ/D.z (m+1))

/-- The threshold for the geometric ratio is fixed before the
frequency tends to infinity. The prime sum may use open endpoints. -/
theorem available200 (D : Mesh) (q : ℕ → ℕ) {η : ℝ} (hη : 0 < η) (C : ℝ) :
    ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a, ∀ᶠ j : ℕ in atTop,
      C < (Real.exp δ)^j * (-main200 D q 1 + η) +
        ∑ m ∈ Finset.range D.N, (q m : ℝ) *
          ∑ p ∈ cellPrimes183 D ((Real.exp δ)^j) (Real.exp δ) m, Real.log p.val := by
  have hc : Continuous (fun δ => main200 D q (Real.exp δ)) := by
    unfold main200
    apply continuous_finsetSum
    intro m _
    exact continuous_const.mul (continuous_const.sub (Real.continuous_exp.div_const _))
  have hl : Tendsto (fun δ => main200 D q (Real.exp δ)) (𝓝 0) (𝓝 (main200 D q 1)) := by
    simpa only [Real.exp_zero] using hc.tendsto 0
  have he := hl.eventually (lt_mem_nhds
    (sub_lt_self (main200 D q 1) (show 0 < η/3 by linarith)))
  obtain ⟨a,ha,hh⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨a,ha,fun δ hδ => ?_⟩
  have hr := Real.one_lt_exp_iff.mpr hδ.1
  have hd : dist δ 0 < a := by
    simpa only [Real.dist_eq,sub_zero,abs_of_pos hδ.1] using hδ.2
  exact eventuallyMargin183 hr hη (hh hd)
    (thetaWeighted200 D q hr (show 0 < η/3 by linarith))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.main200
#print axioms Erdos366.Skeleton.Neutral.available200
