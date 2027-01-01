import SK159End
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
open Erdos366.GraphFit Finset
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.Beal.ProbeCalculus Erdos366.LeafScale
set_option maxHeartbeats 7600000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


theorem feeDelta : Tendsto (fun G : ℕ => Real.exp (-(Real.log G)^2)) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_pow_atTop two_ne_zero).comp Erdos366.LeafScale.log_top)

/-- Every fixed multiple of the endpoint error is eventually below
any prescribed inverse power. The extra power absorbs the constant. -/
theorem fastDelta (C : ℝ) (k : ℕ) :
    ∀ᶠ G : ℕ in atTop, C * Real.exp (-(Real.log G)^2) ≤ tiny k G := by
  filter_upwards [Erdos366.LeafScale.log_top.eventually (eventually_ge_atTop ((↑(k+1 : ℕ)):ℝ)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop C),
    eventually_gt_atTop 0] with G h hC hG
  have hg : 0 < (G:ℝ) := by exact_mod_cast hG
  have hδ : Real.exp (-(Real.log G)^2) ≤ 1 / (G:ℝ)^(k+1) := by
    rw [Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    calc
      _ = Real.exp ((↑(k+1 : ℕ):ℝ) * Real.log G) := by rw [Real.exp_nat_mul,Real.exp_log hg]
      _ ≤ _ := Real.exp_le_exp.mpr (by
        rw [sq]
        exact mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg G))
  apply (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le).trans
  apply (mul_le_mul_of_nonneg_left hδ hg.le).trans
  unfold tiny
  rw [pow_succ]
  exact le_of_eq (by field_simp)

/-- The plan scale cancels from both endpoints before taking limits. -/
theorem reciprocal_eq (p : Plan d G) (z : L × Gal(E/ℚ) × Band) :
    reciprocal d p z =
    ((share d z.1)⁻¹ * (1/z.2.2.hi) * Real.exp (-(Real.exp (-(Real.log G)^2))),
     (share d z.1)⁻¹ * (1/z.2.2.lo) * Real.exp (Real.exp (-(Real.log G)^2))) := by
  have hs : 0 < share d z.1 := by unfold share; positivity
  have hlo := z.2.2.pos
  have hhi := hlo.trans z.2.2.lt
  have hp := p.pos
  unfold Calibration.reciprocal expanded
  dsimp only
  apply Prod.ext
  · dsimp only
    rw [Real.exp_neg (Real.exp _)]
    field_simp
  · dsimp only
    rw [Real.exp_neg (Real.exp _)]
    field_simp

/-- A direct two-sided error estimate from exp(-δ) ≥ 1-δ. -/
theorem fastEndpoints {δ a b : ℝ} (hδ : 0 ≤ δ) (h1 : δ ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a * Real.exp δ - b * Real.exp (-δ) - (a - b)| ≤ (a * Real.exp 1 + b) * δ := by
  have h := Real.add_one_le_exp (-δ)
  have hl : 1 - Real.exp (-δ) ≤ δ := by linarith only [h]
  have hr : Real.exp δ - 1 ≤ Real.exp 1 * δ := by
    have hh := mul_le_mul_of_nonneg_left hl (Real.exp_pos δ).le
    rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h1) hδ)
  rw [abs_of_nonneg]
  · linarith only [mul_le_mul_of_nonneg_left hr ha, mul_le_mul_of_nonneg_left hl hb]
  · linarith only [mul_le_mul_of_nonneg_left (Real.one_le_exp hδ) ha,
      mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hδ)) hb]

/-- Fixed leaf and fixed nominal labels. No rate is needed for the
other coordinates of the plan. -/
theorem fastLength (q : ∀ G : ℕ, Plan d G) (l : L) (U : Labels E L)
    (hu : ∀ z ∈ U, z.1 = l) (k : ℕ) :
    ∀ᶠ G : ℕ in atTop,
      |(∑ z ∈ U, ((reciprocal d (q G) z).2 - (reciprocal d (q G) z).1)) -
        (∑ z ∈ U, (1/z.2.2.lo - 1/z.2.2.hi)) / share d l| ≤ tiny k G := by
  let a := fun z : L × Gal(E/ℚ) × Band => (share d l)⁻¹ * (1/z.2.2.lo)
  let b := fun z : L × Gal(E/ℚ) × Band => (share d l)⁻¹ * (1/z.2.2.hi)
  filter_upwards [fastDelta (∑ z ∈ U, (a z * Real.exp 1 + b z)) k] with G hG
  rw [sum_div,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ hG
  rw [sum_mul]
  apply sum_le_sum
  intro z hz
  have hlo := z.2.2.pos
  have hhi := hlo.trans z.2.2.lt
  have hs : 0 < share d l := by unfold share; positivity
  rw [reciprocal_eq,hu z hz]
  rw [show (1/z.2.2.lo - 1/z.2.2.hi) / share d l = a z - b z by unfold a b; ring]
  exact fastEndpoints (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
    (by positivity) (by positivity)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.feeDelta
#print axioms Erdos366.Skeleton.Neutral.fastDelta
#print axioms Erdos366.Skeleton.Neutral.reciprocal_eq
#print axioms Erdos366.Skeleton.Neutral.fastEndpoints
#print axioms Erdos366.Skeleton.Neutral.fastLength
