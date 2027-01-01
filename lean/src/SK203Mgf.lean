import SK187Mix
import Mathlib.Algebra.Order.BigOperators.Expect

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



open Real
open scoped BigOperators

variable {I J : Type} [Fintype I] [Fintype J]

/-- Direct factorization on all words, including the zero-letter case. -/
theorem product203 (f : I → J → ℝ) :
    (𝔼 w : I → J, ∏ i, f i (w i)) = ∏ i, 𝔼 j, f i j := by
  simp only [Fintype.expect_eq_sum_div_card, Finset.prod_div_distrib,
    Fintype.prod_sum (κ := fun _ : I => J) f, Finset.prod_const, Finset.card_univ,
    Fintype.card_fun, Nat.cast_pow]

variable [Nonempty J]

theorem mean203 (a : I → J → ℝ) :
    (𝔼 w : I → J, ∑ i, a i (w i)) = ∑ i, 𝔼 j, a i j := by
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.expect_equiv (Equiv.funSplitAt i J) (fun w => a i (w i))
    (fun z => a i z.1) (fun _ => rfl)]
  simp only [← Finset.univ_product_univ, Finset.expect_product, Fintype.expect_const]

/-- The argument for a single factor adapts the quadratic estimate of
OAI.NumberTheory.Beal.Calibration.TreeValidity to either sign and an arbitrary scale. -/
theorem letter203 {H : ℝ} (a : J → ℝ) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ H)
    (s : ℝ) (hs : |s| * H ≤ 1) :
    (𝔼 j, exp (s * (a j - 𝔼 k, a k))) ≤ exp ((|s| * H)^2) := by
  have hm0 : 0 ≤ 𝔼 k, a k := Finset.expect_nonneg fun k _ => (ha k).1
  have hm1 : (𝔼 k, a k) ≤ H := Finset.expect_le Finset.univ_nonempty fun k _ => (ha k).2
  have pt (j : J) : exp (s * (a j - 𝔼 k, a k)) ≤
      (|s| * H)^2 + 1 + s * (a j - 𝔼 k, a k) := by
    have h : |s * (a j - 𝔼 k, a k)| ≤ |s| * H := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left (abs_le.mpr ?_) (abs_nonneg _)
      constructor <;> linarith only [hm0, hm1, (ha j).1, (ha j).2]
    have h' := (abs_le.mp (abs_exp_sub_one_sub_id_le (h.trans hs))).2
    rw [← sq_abs] at h'
    linarith only [h'.trans (pow_le_pow_left₀ (abs_nonneg _) h 2)]
  refine (Finset.expect_le_expect fun j _ => pt j).trans ?_
  rw [Finset.expect_add_distrib, ← Finset.mul_expect, Finset.expect_sub_distrib,
    Fintype.expect_const, Fintype.expect_const, sub_self, mul_zero, add_zero]
  exact add_one_le_exp _

/-- No distributional approximation is involved. The means and products
are finite uniform averages on the whole word space. -/
theorem word203 {H : ℝ} (a : I → J → ℝ) (ha : ∀ i j, 0 ≤ a i j ∧ a i j ≤ H)
    (s : ℝ) (hs : |s| * H ≤ 1) :
    (𝔼 w : I → J, exp (s * ((∑ i, a i (w i)) - 𝔼 u : I → J, ∑ i, a i (u i)))) ≤
      exp (Fintype.card I * (|s| * H)^2) := by
  simp only [mean203 a, ← Finset.sum_sub_distrib, Finset.mul_sum, exp_sum]
  rw [product203 (fun i j => exp (s * (a i j - 𝔼 k, a i k)))]
  calc
    _ ≤ ∏ _i : I, exp ((|s| * H)^2) := by
      exact Finset.prod_le_prod₀ (fun _ _ => Finset.expect_nonneg fun _ _ => (exp_pos _).le)
        (fun i _ => letter203 (a i) (ha i) s hs)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, exp_nat_mul]

omit [Nonempty J] in
/-- Integrated excess over a threshold, from the exponential moment. -/
theorem excess203 (f : J → ℝ) {s : ℝ} (hs : 0 < s) (B : ℝ)
    (hm : (𝔼 j, exp (s * f j)) ≤ exp 1) :
    (𝔼 j, max (f j - B) 0) ≤ exp (-(s*B)) * exp 1 / s := by
  apply (le_div_iff₀' hs).mpr
  rw [Finset.mul_expect]
  refine le_trans (b := exp (-(s*B)) * (𝔼 j, exp (s * f j))) ?_
    (mul_le_mul_of_nonneg_left hm (exp_pos _).le)
  rw [Finset.mul_expect]
  apply Finset.expect_le_expect
  intro j _
  rw [← exp_add, mul_max_of_nonneg _ _ hs.le, mul_zero, mul_sub, neg_add_eq_sub]
  exact max_le ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)) (exp_pos _).le

/-- At most G independent bounded increments. Both clipped means are
controlled at the same threshold, also when G = 1. -/
theorem tails203 (I J : Type) [Fintype I] [Fintype J] [Nonempty J]
    (G : ℕ) (hg : 0 < G) (hi : Fintype.card I ≤ G)
    {H : ℝ} (hH : 0 < H) (a : I → J → ℝ) (ha : ∀ i j, 0 ≤ a i j ∧ a i j ≤ H) :
    let d : (I → J) → ℝ := fun w => ∑ i, a i (w i)
    let μ := 𝔼 w, d w
    let B := 150 * H * Real.sqrt G * Real.log G
    let T := Real.exp 1 * H * Real.sqrt G / (G:ℝ)^150
    (𝔼 w, max (d w - (μ+B)) 0) ≤ T ∧ (𝔼 w, max (μ-B-d w) 0) ≤ T := by
  intro d μ B T
  let s : ℝ := 1 / (H * Real.sqrt G)
  have hG : (0 : ℝ) < G := by exact_mod_cast hg
  have hs : 0 < s := by unfold s; positivity
  have hsH : s * H = 1 / Real.sqrt G := by unfold s; field_simp
  have h1 : 1 ≤ Real.sqrt G := Real.one_le_sqrt.mpr (by exact_mod_cast hg)
  have hm (r : ℝ) (hr : |r| = s) : (𝔼 w, exp (r * (d w - μ))) ≤ exp 1 := by
    refine (word203 a ha r ?_).trans ?_
    · rw [hr, hsH]
      exact (div_le_self zero_le_one h1)
    rw [hr, hsH, div_pow, one_pow, Real.sq_sqrt hG.le, ← mul_div_assoc, mul_one]
    exact exp_le_exp.mpr ((div_le_one hG).mpr (by exact_mod_cast hi))
  have hT : exp (-(s * B)) * exp 1 / s = T := by
    have hB : s * B = Real.log ((G : ℝ)^150) := by
      rw [Real.log_pow]
      norm_num
      unfold s B
      field_simp
    rw [exp_neg, hB, Real.exp_log (by positivity)]
    unfold T s
    rw [one_div, div_inv_eq_mul]
    ring
  rw [← hT]
  constructor
  · simp only [← sub_sub]
    exact excess203 (fun w => d w - μ) hs B (hm s (abs_of_pos hs))
  · have hneg : (𝔼 w, exp (s * (μ - d w))) ≤ exp 1 := by
      simpa only [neg_mul, ← mul_neg, neg_sub] using hm (-s) (by rw [abs_neg, abs_of_pos hs])
    simp only [sub_right_comm μ B]
    exact excess203 (fun w => μ - d w) hs B hneg

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.product203
#print axioms Erdos366.Skeleton.Neutral.mean203
#print axioms Erdos366.Skeleton.Neutral.letter203
#print axioms Erdos366.Skeleton.Neutral.word203
#print axioms Erdos366.Skeleton.Neutral.excess203
#print axioms Erdos366.Skeleton.Neutral.tails203
