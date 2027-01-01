import A6Upper
import Mathlib.LinearAlgebra.Lagrange

noncomputable section
open Finset Matrix
namespace Erdos366.A6.Bands
variable {ι : Type} [LinearOrder ι] [Fintype ι] (s : Bands ι)

private theorem diag_mass (i : ι) :
    Real.sqrt (s.F i) * (∑ k, s.R i k) =
    s.m i * ∏ l ∈ univ.filter (· < i), (s.b i - s.a l) / (s.b i - s.b l) := by
  rw [s.R_sum, ← mul_assoc, ← sq, Real.sq_sqrt (s.F_pos i).le, F, mul_assoc, ← prod_mul_distrib]
  have h : ∏ l ∈ univ.filter (i < ·), (s.b l - s.b i) / (s.a l - s.b i) *
      ((s.b i - s.a l) / (s.b i - s.b l)) = 1 := by
    refine prod_eq_one fun l hl => ?_
    have e := s.sep (mem_filter.mp hl).2
    have e' := e.trans (s.width l)
    rw [← neg_sub (s.a l) (s.b i), ← neg_sub (s.b l) (s.b i), neg_div_neg_eq]
    field_simp
    exact div_self (sub_ne_zero.mpr e.ne')
  rw [h, mul_one]

private theorem col_term (j i : ι) (hi : i ∈ insert j (univ.filter (· < j))) :
    s.R i j * (∑ k, s.R i k) = s.m j *
      ((∏ l ∈ univ.filter (· < j), (s.b i - s.a l)) /
      ∏ l ∈ (insert j (univ.filter (· < j))).erase i, (s.b i - s.b l)) := by
  rcases mem_insert.mp hi with hij|hi
  · subst i
    rw [s.R_diag, s.diag_mass, erase_insert (by simp), prod_div_distrib]
  have hij := (mem_filter.mp hi).2
  let A := univ.filter (· < j)
  let D := univ.filter (· < i)
  let E := univ.filter (fun l => i < l ∧ l < j)
  have hde : Disjoint D E := disjoint_left.mpr fun l hd he =>
    (mem_filter.mp hd).2.not_gt (mem_filter.mp he).2.1
  have hs : A.erase i = D ∪ E := by
    ext l
    simp only [A, D, E, mem_erase, mem_filter, mem_union, mem_univ, true_and]
    constructor
    · intro h
      exact (lt_or_gt_of_ne h.1).imp id fun h' => ⟨h', h.2⟩
    · rintro (h|h)
      · exact ⟨h.ne, h.trans hij⟩
      · exact ⟨h.1.ne', h.2⟩
  have hx : (insert j A).erase i = insert j (D ∪ E) := by
    rw [← hs, erase_insert_of_ne hij.ne']
  have hy : j ∉ D ∪ E := by simp [D, E, hij.not_gt]
  have hz : ∏ l ∈ A, (s.b i - s.a l) = s.m i *
      ((∏ l ∈ D, (s.b i - s.a l)) * ∏ l ∈ E, (s.b i - s.a l)) := by
    rw [← prod_union hde, ← hs]
    exact (mul_prod_erase A (fun l => s.b i - s.a l) hi).symm
  have hr : s.R i j = Real.sqrt (s.F i) * s.m j / (s.b i - s.b j) *
      (∏ l ∈ E, (s.b i - s.a l) / (s.b i - s.b l)) := by simp [R, hij, hij.ne, E]
  rw [hr, hx, hz, prod_insert hy, prod_union hde]
  calc
    _ = (Real.sqrt (s.F i) * (∑ k, s.R i k)) * s.m j / (s.b i - s.b j) *
        (∏ l ∈ E, (s.b i - s.a l) / (s.b i - s.b l)) := by ring
    _ = _ := by
      rw [s.diag_mass, prod_div_distrib, prod_div_distrib]
      dsimp [D]
      simp only [div_eq_mul_inv, _root_.mul_inv_rev]
      ring

/-- The prefix interpolation identity gives the prescribed row sums of the Gram matrix. -/
theorem gram_one : (s.Rᵀ * s.R) *ᵥ (fun _ => 1) = s.m := by
  funext j
  rw [← mulVec_mulVec]
  simp only [mulVec, dotProduct, transpose_apply, mul_one]
  let A := univ.filter (· < j)
  let T := insert j A
  have hb : StrictMono s.b := fun _ l h => (s.sep h).trans (s.width l)
  have hj : j ∉ A := by simp [A]
  have hd : (T.card : WithBot ℕ) = (Lagrange.nodal A s.a).degree + 1 := by
    rw [Lagrange.degree_nodal, show T.card = A.card + 1 from card_insert_of_notMem hj]
    simp
  have hl := Lagrange.leadingCoeff_eq_sum (hb.injective.injOn (s := (T : Set ι))) hd
  rw [Lagrange.nodal_monic.leadingCoeff] at hl
  simp only [Lagrange.eval_nodal] at hl
  rw [← sum_subset (subset_univ T) (by
    intro i _ hi
    have hji : j < i := lt_of_le_of_ne
      (le_of_not_gt fun h => hi (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, h⟩)))
      (fun h => hi (h ▸ mem_insert_self _ _))
    rw [s.R_zero hji, zero_mul])]
  calc
    _ = s.m j * ∑ i ∈ T, ((∏ l ∈ A, (s.b i - s.a l)) /
        ∏ l ∈ T.erase i, (s.b i - s.b l)) := by
      rw [mul_sum]
      exact sum_congr rfl (s.col_term j)
    _ = _ := by rw [← hl, mul_one]

#print axioms diag_mass
#print axioms col_term
#print axioms gram_one

end Erdos366.A6.Bands
