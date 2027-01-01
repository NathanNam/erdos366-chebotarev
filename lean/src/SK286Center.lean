import SK281End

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
variable {I B X : Type} [Fintype I] [Fintype B] [Fintype X]
  [Nonempty I] [Nonempty B] [Nonempty X]

def err286 (y m : ℝ) (a : ℂ) : ℝ := m / 2 * ((‖a‖^2+1)/y^2-1)

/-- Only the pooled RMS must be controlled. The error can be positive
at a particular input, embedding, or sensor. -/
theorem pooled286 (a : I → B → X → ℂ) {m y : ℝ} (hm : 0 < m) (hy : 1 ≤ y)
    (h : (𝔼 k : I, 𝔼 φ : B, 𝔼 x : X, ‖a k φ x‖^2) + 1 ≤ y^2) :
    (𝔼 φ : B, ∑ k : I, 𝔼 x : X, err286 y m (a k φ x)) ≤ 0 := by
  have hp : 0 < y := zero_lt_one.trans_le hy
  rw [expect_sum_comm, ← Fintype.card_mul_expect]
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  simp only [err286,expect_add_distrib,Fintype.expect_const,← mul_expect,
    expect_sub_distrib,← expect_div]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (sub_nonpos.mpr ((div_le_one (pow_pos hp 2)).mpr h))

theorem assemble286 (a b : I → B → X → ℂ) (f : I → B → X → ℝ)
    (g : I → B → ℝ) (t : B → ℝ) (w : ℝ) {κ m n y : ℝ}
    (hk : 0 < κ) (hm : 0 < m) (hn : 0 < n) (hy : 1 ≤ y)
    (hA : (𝔼 k : I, 𝔼 φ : B, 𝔼 x : X, ‖a k φ x‖^2) + 1 ≤ y^2)
    (hB : (𝔼 k : I, 𝔼 φ : B, 𝔼 x : X, ‖b k φ x‖^2) + 1 ≤ y^2)
    (hsample : ∀ k φ x, κ * f k φ x - g k φ + κ * w ≤
      κ * (t φ + err286 y m (a k φ x) + err286 y n (b k φ x))) :
    (𝔼 φ, (κ * (∑ k, 𝔼 x, f k φ x) - ∑ k, g k φ)) + κ * ((Fintype.card I : ℝ) * w) ≤
      κ * (Fintype.card I * (𝔼 φ, t φ)) := by
  have h := expect_le_expect (s := univ) fun φ _ =>
    sum_le_sum (s := univ) fun k _ =>
      expect_le_expect (s := univ) fun x _ => hsample k φ x
  simp only [expect_add_distrib,Fintype.expect_const,← mul_expect,expect_sub_distrib,
    sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at h ⊢
  linarith only [h,mul_nonpos_of_nonneg_of_nonpos hk.le (pooled286 a hm hy hA),
    mul_nonpos_of_nonneg_of_nonpos hk.le (pooled286 b hn hy hB)]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.err286
#print axioms Erdos366.Skeleton.Neutral.pooled286
#print axioms Erdos366.Skeleton.Neutral.assemble286
