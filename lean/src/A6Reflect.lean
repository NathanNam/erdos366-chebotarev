import A6Metric

noncomputable section
open Finset Matrix
namespace Erdos366.A6.Bands
variable {ι : Type} [LinearOrder ι] (s : Bands ι)

/-- Reversing the order in the index type avoids any reindexing of matrices. -/
def reflect : Bands ιᵒᵈ where
  a := fun i => -s.b i
  b := fun i => -s.a i
  width := fun i => neg_lt_neg (s.width i)
  side := fun i => (s.side i).symm.imp (neg_neg_of_pos) (neg_pos.mpr)
  sep := fun {i j} h => neg_lt_neg (s.sep (i:=j) (j:=i) h)

theorem reflect_m : s.reflect.m = s.m := by
  funext i
  simp [reflect, m, sub_eq_add_neg, add_comm]

def onesWidth : Matrix ι ι ℝ := Matrix.of fun _ j => s.m j

def revB : Matrix ι ι ℝ := s.reflect.B

private theorem reflect_B : s.B + s.revB = s.onesWidth := by
  ext i j
  change (if i = j then s.b i else if i < j then s.m j else 0) +
    (if i = j then -s.a i else if j < i then s.reflect.m j else 0) = s.m j
  rw [s.reflect_m]
  rcases lt_trichotomy i j with h|h|h
  · simp [h,h.ne,h.not_gt]
  · subst j
    simp [m,sub_eq_add_neg]
  · simp [h,h.ne',h.not_gt]

variable [Fintype ι]
theorem reflect_F (i : ι) : s.reflect.F (OrderDual.toDual i) = s.Frev i := by
  unfold F Frev
  rw [s.reflect_m]
  change s.m i * (∏ j ∈ univ.filter (i < ·), (-s.a i - -s.b j) / (-s.a i - -s.a j)) *
    (∏ j ∈ univ.filter (· < i), (-s.a j - -s.a i) / (-s.b j - -s.a i)) = _
  simp only [neg_sub_neg]
  ring

def S : Matrix ι ι ℝ := s.reflect.R

theorem reflect_gram : s.Rᵀ * s.R = s.Sᵀ * s.S := by
  let Q := s.Sᵀ * s.S
  have hm : Q *ᵥ (fun _ => 1) = s.m := s.reflect.gram_one.trans s.reflect_m
  have hsym : Qᵀ = Q := by simp [Q, transpose_mul]
  have hu : Q * s.onesWidth = s.onesWidthᵀ * Q := by
    have hr (j : ι) : ∑ k, Q j k = s.m j := by
      simpa only [mulVec, dotProduct, mul_one] using congrFun hm j
    have hc (j : ι) : ∑ k, Q k j = s.m j := by
      change ∑ k, Qᵀ j k = s.m j
      rw [hsym, hr]
    ext i j
    simp only [Matrix.mul_apply, onesWidth, of_apply, transpose_apply,
      ← sum_mul, ← mul_sum, hr, hc]
  apply s.unique_gram Q _ hm
  rw [← s.reflect_B, mul_add, transpose_add, add_mul,
    show Q * s.revB = s.revBᵀ * Q from s.reflect.gram_comm] at hu
  exact add_right_cancel hu

#print axioms reflect_m
#print axioms reflect_B
#print axioms reflect_F
#print axioms reflect_gram

end Erdos366.A6.Bands
