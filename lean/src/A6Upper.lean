import A6Data

noncomputable section
open Finset Matrix
namespace Erdos366.A6.Bands
variable {ι : Type} [LinearOrder ι] [Fintype ι] (s : Bands ι)

/-- Upper triangular eigenvector matrix with the prescribed positive pivots. -/
def R : Matrix ι ι ℝ := Matrix.of fun i j =>
  if i = j then Real.sqrt (s.F i) else if i < j then
    Real.sqrt (s.F i) * s.m j / (s.b i - s.b j) *
      (∏ l ∈ univ.filter (fun l => i < l ∧ l < j), (s.b i - s.a l) / (s.b i - s.b l))
  else 0

theorem R_zero {i j : ι} (h : j < i) : s.R i j = 0 := by
  simp [R, h.ne', h.not_gt]

theorem R_diag (i : ι) : s.R i i = Real.sqrt (s.F i) := by
  simp [R]

theorem F_pos (i : ι) : 0 < s.F i := by
  refine mul_pos (mul_pos (sub_pos.mpr (s.width i)) (prod_pos fun j hj => ?_))
    (prod_pos fun j hj => ?_)
  · have h := (s.sep (mem_filter.mp hj).2).trans (s.width i)
    exact div_pos (sub_pos.mpr ((s.width j).trans h)) (sub_pos.mpr h)
  · have h := s.sep (mem_filter.mp hj).2
    exact div_pos (sub_pos.mpr (h.trans (s.width j))) (sub_pos.mpr h)

omit [Fintype ι] in
private theorem ratio_pos (s : Bands ι) {i j : ι} (h : i < j) :
    0 < (s.b i - s.a j) / (s.b i - s.b j) := by
  exact div_pos_of_neg_of_neg (sub_neg.mpr (s.sep h))
    (sub_neg.mpr ((s.sep h).trans (s.width j)))

theorem R_neg {i j : ι} (h : i < j) : s.R i j < 0 := by
  simp only [R, of_apply, ite_eq_right h.ne, ite_eq_left h]
  refine mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg ?_ ?_) (prod_pos fun l hl => ?_)
  · exact mul_pos (Real.sqrt_pos.mpr (s.F_pos i)) (sub_pos.mpr (s.width j))
  · exact sub_neg.mpr ((s.sep h).trans (s.width j))
  · exact s.ratio_pos (mem_filter.mp hl).2.1

/-- The ordered product telescopes on every initial segment containing the pivot. -/
private theorem R_segment (i : ι) (T : Finset ι) (hi : i ∈ T)
    (down : ∀ j ∈ T, ∀ l, l < j → l ∈ T) :
    ∑ j ∈ T, s.R i j = Real.sqrt (s.F i) *
      ∏ j ∈ T.filter (i < ·), (s.b i - s.a j) / (s.b i - s.b j) := by
  let U := T.filter (i < ·)
  let f := fun j => s.m j / (s.b i - s.b j)
  have factor (j : ι) (h : i < j) :
      (s.b i - s.a j) / (s.b i - s.b j) = 1 + f j := by
    have hn := sub_ne_zero.mpr ((s.sep h).trans (s.width j)).ne
    dsimp [f, m]
    field_simp
    ring
  have split : ∑ j ∈ T, s.R i j = Real.sqrt (s.F i) + ∑ j ∈ U, s.R i j := by
    have hdiag : ∑ j ∈ T, (if j = i then Real.sqrt (s.F i) else 0) =
        Real.sqrt (s.F i) := by simp [hi]
    rw [← hdiag, show U = T.filter (i < ·) from rfl, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h.ne', h]
    · subst j
      simp [R_diag]
    · simp [h.ne, h.not_gt, s.R_zero h]
  rw [split, prod_congr (show T.filter (i < ·) = U from rfl)
    (fun j hj => factor j (mem_filter.mp hj).2), prod_one_add_ordered,
    mul_add, mul_one, mul_sum]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨hjT, hij⟩ := mem_filter.mp hj
  have hseg : univ.filter (fun l => i < l ∧ l < j) = U.filter (· < j) := by
    ext l
    simp only [U, mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨⟨down j hjT l h.2, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  simp only [R, of_apply, ite_eq_right hij.ne, ite_eq_left hij]
  rw [prod_congr hseg (fun l hl => factor l (mem_filter.mp (mem_filter.mp hl).1).2)]
  dsimp [f]
  ring

theorem R_sum (i : ι) :
    ∑ j, s.R i j = Real.sqrt (s.F i) *
      ∏ j ∈ univ.filter (i < ·), (s.b i - s.a j) / (s.b i - s.b j) :=
  s.R_segment i univ (mem_univ i) fun _ _ _ _ => mem_univ _

theorem R_sum_pos (i : ι) : 0 < ∑ j, s.R i j := by
  rw [s.R_sum]
  exact mul_pos (Real.sqrt_pos.mpr (s.F_pos i))
    (prod_pos fun _ hj => s.ratio_pos (mem_filter.mp hj).2)

theorem R_B : s.R * s.B = diagonal s.b * s.R := by
  ext i j
  rw [Matrix.mul_apply, Matrix.diagonal_mul]
  have expand : ∑ k, s.R i k * s.B k j =
      s.R i j * s.b j + (∑ k ∈ univ.filter (· < j), s.R i k) * s.m j := by
    have hdiag : ∑ k, (if k = j then s.R i k * s.b j else 0) = s.R i j * s.b j := by
      simp
    rw [← hdiag, sum_mul, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    by_cases h : k = j
    · subst k
      simp [B]
    · simp [B, h, mul_ite]
  rw [expand]
  by_cases h : i < j
  · rw [s.R_segment i _ (mem_filter.mpr ⟨mem_univ _, h⟩)
      (fun k hk l hl => mem_filter.mpr ⟨mem_univ _, hl.trans (mem_filter.mp hk).2⟩)]
    have hseg : (univ.filter (· < j)).filter (i < ·) =
        univ.filter (fun l => i < l ∧ l < j) := by
      ext l
      simp [and_comm]
    rw [hseg]
    simp only [R, of_apply, ite_eq_right h.ne, ite_eq_left h]
    have hn := sub_ne_zero.mpr ((s.sep h).trans (s.width j)).ne
    field_simp
    ring
  · have hz : ∑ k ∈ univ.filter (· < j), s.R i k = 0 :=
      sum_eq_zero fun _ hk => s.R_zero (lt_of_lt_of_le (mem_filter.mp hk).2 (le_of_not_gt h))
    rw [hz, zero_mul, add_zero]
    rcases lt_or_eq_of_le (le_of_not_gt h) with hji | hji
    · simp [s.R_zero hji]
    · subst j
      exact mul_comm _ _

#print axioms R_zero
#print axioms R_diag
#print axioms F_pos
#print axioms ratio_pos
#print axioms R_neg
#print axioms R_segment
#print axioms R_sum
#print axioms R_sum_pos
#print axioms R_B

end Erdos366.A6.Bands
