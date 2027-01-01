import SK1158Exact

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


open Finset Real Gauss PowerPrice
open scoped BigOperators
set_option maxHeartbeats 2500000

theorem twoMean1158 (x X t L B : ℝ) (ht : 0 < t) (hL : 0 < L)
    (hscale : L^2 = X+t^2) (hB : 1 ≤ B) (hx : x ≤ B*X) :
    exp (2 * (-log L + log t)) * 1 + exp (2 * (-log L)) * x ≤ B := by
  rw [show 2 * (-log L + log t) = -(log L+log L)+(log t+log t) by ring,
    show 2 * (-log L) = -(log L+log L) by ring,exp_add,exp_neg,
    exp_add,exp_add,exp_log hL,exp_log ht]
  rw [mul_one,← mul_add,← sq,← sq,inv_mul_le_iff₀ (by positivity)]
  rw [hscale]
  nlinarith only [hx,mul_le_mul_of_nonneg_right hB (sq_nonneg t)]

theorem normalizedLimit1158 {S : Type} [Fintype S] (κ : ℝ) (m : S → ℝ) :
    Tendsto (fun b : ℕ => κ * ∑ s, m s / 2 * (1+1/(b:ℝ)^2))
      atTop (𝓝 (κ * ∑ s, m s/2)) := by
  have ht : Tendsto (fun b : ℕ => (1:ℝ)/(b:ℝ)^2) atTop (𝓝 0) := by
    simp only [one_div]
    exact (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0) |>.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  apply tendsto_const_nhds.mul
  apply tendsto_finsetSum
  intro s _
  simpa only [add_zero,mul_one] using
    ((tendsto_const_nhds (x:=m s/2)).mul ((tendsto_const_nhds (x:=(1:ℝ))).add ht))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.twoMean1158
#print axioms Erdos366.Skeleton.Neutral.normalizedLimit1158
