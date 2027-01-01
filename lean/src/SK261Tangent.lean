import SK260Window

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


open Finset
open scoped BigOperators

/-- A quadratic tangent converts a pooled second-moment bound into a
first-moment bound. The logarithmic tangent then uses both moments. -/
theorem logMean261 {ι : Type} [Fintype ι] [Nonempty ι] (Y : ι → ℝ) {b : ℝ}
    (hy : ∀ i, 1 ≤ Y i) (hb : 1 ≤ b) (hm : (𝔼 i, (Y i)^2) ≤ b^2) :
    (𝔼 i, Real.log ((Y i)^2 + jointConstant * Y i)) ≤ Real.log (b^2 + jointConstant * b) := by
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hc : 0 < jointConstant := lt_trans (by norm_num) constantLower241
  have hmean : (𝔼 i, Y i) ≤ b := by
    have hquad (i : ι) : (2*b) * Y i ≤ (Y i)^2 + b^2 := by
      nlinarith only [sq_nonneg (Y i - b)]
    have h := expect_le_expect (s := univ) fun i _ => hquad i
    rw [← mul_expect,expect_add_distrib,Fintype.expect_const] at h
    apply (mul_le_mul_iff_right₀ (show 0 < 2*b by positivity)).mp
    linarith only [h,hm]
  let F := fun r : ℝ => r^2 + jointConstant * r
  have hF (r : ℝ) (hr : 0 < r) : 0 < F r := by unfold F; positivity
  have hsum : (𝔼 i, F (Y i)) ≤ F b := by
    unfold F
    rw [expect_add_distrib,← mul_expect]
    exact add_le_add hm (mul_le_mul_of_nonneg_left hmean hc.le)
  have ht := expect_le_expect (s := univ) fun i _ =>
    tangent241 (hF b hb') (hF (Y i) (zero_lt_one.trans_le (hy i)))
  simp only [← mul_expect,expect_sub_distrib,Fintype.expect_const] at ht
  apply sub_nonpos.mp
  apply (mul_le_mul_iff_right₀ (hF b hb')).mp
  rw [mul_zero]
  exact ht.trans (sub_nonpos.mpr hsum)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.logMean261
