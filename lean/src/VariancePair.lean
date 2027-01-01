import VarianceDef

/-! A single system of Kraft shares cannot be optimal at counts n and 2n
for the same row. The argument needs no relation between the two sets of
marked leaves and uses only that each indicator takes values zero or one. -/
namespace Global366.SlotEnergy.Component.Splice.Cross
open Finset GainLink.Packet
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
variable {K P S L : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Fintype P] [Fintype S] [Fintype L] {x y : K} {n : ℕ}

private theorem square_one (u s t : ℝ) (hs : 0 < s) :
    2*t*u - t^2*s ≤ u^2/s := by
  rw [le_div_iff₀ hs]
  nlinarith only [sq_nonneg (u-t*s)]

private theorem square_pair (u v s t : ℝ) (hs : 0 < s)
    (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1) :
    24*t*(2*u+5*v)-144*t^2*s ≤ 25*(u^2/s + v^2/s) := by
  have h : (2*u+5*v)^2 ≤ 25*(u^2+v^2) := by
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> norm_num
  rw [← add_div, ← mul_div_assoc, le_div_iff₀ hs]
  nlinarith only [sq_nonneg (2*u+5*v-12*t*s),h]

omit [IsGalois ℚ K] in
private theorem counts_cast (D : Inputs x y P S L n) (i : P) (g : Aut K) (u : ℝ) :
    (∑ l, (indicator D.marked i l g u : ℝ)) = (counts D.marked i g u : ℝ) := by
  simp only [counts,Nat.cast_sum]

omit [IsGalois ℚ K] in
private theorem binary (D : Inputs x y P S L n) (i : P) (g : Aut K) (u : ℝ) (l : L) :
    (indicator D.marked i l g u : ℝ) = 0 ∨ (indicator D.marked i l g u : ℝ) = 1 := by
  unfold indicator
  split <;> simp

omit [IsGalois ℚ K] in
theorem variance_nonneg (D : Inputs x y P S L n) (i : P) (g : Aut K) (u : ℝ) :
    0 ≤ variance D i g u := by
  have h := sum_le_sum (s := univ) fun l _ =>
    square_one (indicator D.marked i l g u : ℝ) ((2:ℝ)^D.depth l)⁻¹
      (counts D.marked i g u : ℝ) (by positivity)
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, D.kraft,counts_cast] at h
  unfold variance
  linarith only [h]

omit [IsGalois ℚ K] in
theorem variance_pair (D : Inputs x y P S L n) (i : P) (g : Aut K) {a b : ℝ}
    (ha : counts D.marked i g a = n) (hb : counts D.marked i g b = 2*n) :
    19/25 * (n:ℝ)^2 ≤ variance D i g a + variance D i g b := by
  have h := sum_le_sum (s := univ) fun l _ =>
    square_pair _ _ ((2:ℝ)^D.depth l)⁻¹ (n:ℝ) (by positivity)
      (binary D i g a l) (binary D i g b l)
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, D.kraft, sum_add_distrib, ← mul_sum,
    ← mul_sum,counts_cast,counts_cast,ha,hb, ← mul_sum,sum_add_distrib] at h
  unfold variance
  rw [ha,hb]
  push_cast at h ⊢
  linarith only [h]

end
end Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross

#print axioms variance_nonneg
#print axioms variance_pair
