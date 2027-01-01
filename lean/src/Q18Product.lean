import Q18Matrix

namespace Erdos366.Flag
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {E J V : Type} [Field E] [Fintype J] [DecidableEq J] [AddCommGroup V] [Module E V]
variable (q : J → ℕ) (b c w : J → V)

/- Product from level 1 through the largest order. Rows of order zero
never contribute. Each matrix expresses the new rows in terms of the old. -/
variable (E) in
def multDet (q : J → ℕ) (b c : J → V) : E :=
  ∏ n ∈ Finset.range (Finset.univ.sup q), (change E q (n+1) b c).det

theorem multDet_self (h : LinearIndependent E b) : multDet E q b b = 1 := by
  unfold multDet
  exact Finset.prod_eq_one fun n _ => by rw [change_id q (n+1) b h,Matrix.det_one]

theorem multDet_comp (a : Moves E q b c) (z : Moves E q c w) :
    multDet E q b w = multDet E q c w * multDet E q b c := by
  unfold multDet
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun n _ => by rw [change_comp q _ b c w a z,Matrix.det_mul]

theorem multDet_ne (a : Moves E q b c) : multDet E q b c ≠ 0 := by
  have z : Moves E q c b := ⟨a.2.1,a.1,fun l => (a.2.2 l).symm⟩
  have h := multDet_comp q b c b a z
  intro h0
  rw [multDet_self q b a.1,h0,mul_zero] at h
  exact one_ne_zero h

theorem det_replace (i : J) (d : J → E) :
    ((1 : Matrix J J E).updateRow i d).det = d i := by
  have h : ∑ k, d k • (1 : Matrix J J E) k = d := by
    ext k
    simp [Finset.sum_apply, Matrix.one_apply]
  have r := Matrix.det_updateRow_sum (1 : Matrix J J E) i d
  rw [h,Matrix.det_one,smul_eq_mul,mul_one] at r
  exact r

omit [DecidableEq J] [Fintype J] in
theorem levels_count (i : J) (d : E) (n : ℕ) :
    (∏ k ∈ Finset.range n, if k+1 ≤ q i then d else 1) = d ^ min n (q i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ,ih]
    by_cases h : n+1 ≤ q i
    · rw [ite_eq_left h,min_eq_left (by omega : n ≤ q i),min_eq_left h,pow_succ]
    · rw [ite_eq_right h,min_eq_right (by omega : q i ≤ n),min_eq_right (by omega : q i ≤ n+1),mul_one]
end
end Erdos366.Flag
