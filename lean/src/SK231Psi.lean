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


omit [IsGalois ℚ E] in
/-- The leaf share and the multiplicative scaling cancel in the log size.
Expansion adds the same nonnegative correction at every scale. -/
theorem expandedSize231 (l : L) (J : Band) (s : ℝ) (hs : 0 < s) (G : ℕ) :
    Erdos366.Skeleton.Calibration.logSize (expanded d l J s hs G) =
      Erdos366.Skeleton.Calibration.logSize J + 2 * Real.exp (-(Real.log (G : ℝ))^2) := by
  have ha : 0 < share d l * s := mul_pos (by unfold share; positivity) hs
  have hlo := J.pos
  have hhi := J.hi_pos
  simp only [Erdos366.Skeleton.Calibration.logSize, expanded]
  rw [Real.log_div (by positivity) (by positivity), Real.log_div hhi.ne' hlo.ne',
    Real.log_mul (mul_pos ha hhi).ne' (Real.exp_pos _).ne',
    Real.log_mul (mul_pos ha hlo).ne' (Real.exp_pos _).ne',
    Real.log_mul ha.ne' hhi.ne', Real.log_mul ha.ne' hlo.ne',
    Real.log_exp, Real.log_exp]
  ring

/-- The last term of twice the window charge is bounded by one using
the logarithmic tangent at the reciprocal of the aspect ratio. -/
theorem psiRatio231 {z a : ℝ} (hz : 0 < z) (hza : z ≤ a) (ha : a < 1) :
    WindowPrice.psi z ≤ (2 - Real.eulerMascheroniConstant - Real.log (1-a)) / 2 := by
  have hz' := sub_pos.mpr (hza.trans_lt ha)
  have hlog := Real.log_le_log (sub_pos.mpr ha) (sub_le_sub_left hza 1)
  have ht := Real.log_le_sub_one_of_pos (inv_pos.mpr hz)
  rw [Real.log_inv] at ht
  have ht' := mul_le_mul_of_nonneg_left ht hz.le
  rw [mul_sub, mul_inv_cancel₀ hz.ne', mul_one, mul_neg] at ht'
  have hs : -(z * Real.log z / (1-z)) ≤ 1 := by
    rw [← neg_div, div_le_iff₀ hz', one_mul]
    exact ht'
  unfold WindowPrice.psi
  linarith only [hlog, hs]

omit [IsGalois ℚ E] in
/-- Uniform old-marker bound for all leaf scales and enlargement indices. -/
theorem psi231 (C : ℝ) (hC : 0 < C) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ (l : L) (J : Band) (G : ℕ), 1/C ≤ Erdos366.Skeleton.Calibration.logSize J →
      let I := expanded d l J 1 one_pos G
      WindowPrice.psi (I.lo / I.hi) ≤ P := by
  refine ⟨max 0 ((2 - Real.eulerMascheroniConstant - Real.log (1 - Real.exp (-(1/C)))) / 2),
    le_max_left _ _, ?_⟩
  intro l J G hJ I
  have hI : 1/C ≤ Erdos366.Skeleton.Calibration.logSize I := by
    unfold I
    rw [expandedSize231]
    exact hJ.trans (le_add_of_nonneg_right (by positivity))
  have hr : I.lo / I.hi ≤ Real.exp (-(1/C)) := by
    have he := Real.exp_le_exp.mpr (neg_le_neg hI)
    rw [Erdos366.Skeleton.Calibration.logSize, Real.exp_neg, Real.exp_log (div_pos I.hi_pos I.pos), inv_div] at he
    exact he
  exact (psiRatio231 (div_pos I.pos I.hi_pos) hr
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))).trans (le_max_right _ _)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.expandedSize231
#print axioms Erdos366.Skeleton.Neutral.psiRatio231
#print axioms Erdos366.Skeleton.Neutral.psi231
