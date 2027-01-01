import SK228End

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


/-- Exponential damping absorbs both width terms, to every requested
power. No signs of the constants are needed. -/
theorem decay231 (C P A : ℝ) (k : ℕ) :
    ∀ᶠ G : ℕ in atTop, A * (C * G) * (Real.exp 1 / Real.exp G) *
      (P + (C * (G:ℝ)^100 + 1)) ≤ tiny k G := by
  have vanish (n : ℕ) (a : ℝ) :
      Tendsto (fun G : ℕ => a * ((G : ℝ)^n * Real.exp (-(G : ℝ)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
        tendsto_natCast_atTop_atTop).const_mul a
  have h := (vanish (k+1) (A*C*Real.exp 1*(P+1))).add
    (vanish (k+101) (A*C*C*Real.exp 1))
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)+0 < 1)),
    eventually_gt_atTop (0 : ℕ)] with G hg hG
  rw [tiny, le_div_iff₀ (by positivity)]
  simp only [pow_add, Real.exp_neg] at hg
  exact le_trans (le_of_eq (by ring)) hg.le

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.decay231
