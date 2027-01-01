import OrthoFinal

/-! Adjoint for the homogeneous symmetric substitution with inverse
binomial column weights. Both sides use the same first exponent. -/
namespace Global366.SlotEnergy.Component.Splice.Cross
open Finset SymStep
open scoped ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {n : ℕ}

theorem four_parts {i j h : ℕ} (ha : h ≤ i) (hb : h ≤ j) (hc : i + j ≤ n + h) :
    n.choose i * i.choose h * (n-i).choose (j-h) =
      n.choose j * j.choose h * (n-j).choose (i-h) := by
  have hi : i ≤ n := by omega
  have hj : j ≤ n := by omega
  have hx : j - h ≤ n-i := by omega
  have hy : i - h ≤ n-j := by omega
  have hd : n-i-(j-h) = n-j-(i-h) := by omega
  have fact (k l : ℕ) (hk : k ≤ n) (hr : h ≤ k) (hl : l ≤ n-k) :
      n.choose k * k.choose h * (n-k).choose l *
        (h.factorial * (k-h).factorial * l.factorial * (n-k-l).factorial) = n.factorial := by
    calc
      _ = n.choose k * (k.choose h * h.factorial * (k-h).factorial) *
            ((n-k).choose l * l.factorial * (n-k-l).factorial) := by ring
      _ = _ := by rw [Nat.choose_mul_factorial_mul_factorial hr,
        Nat.choose_mul_factorial_mul_factorial hl, Nat.choose_mul_factorial_mul_factorial hk]
  have hp : 0 < h.factorial * (i-h).factorial * (j-h).factorial * (n-i-(j-h)).factorial :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
      (Nat.factorial_pos _)) (Nat.factorial_pos _)
  apply Nat.mul_right_cancel hp
  rw [fact i (j-h) hi ha hx, hd, mul_right_comm h.factorial, fact j (i-h) hj hb hy]

theorem single {i j : ℕ} (hi : i ≤ n) (a b c d : ℂ) :
    entry n i j a b c d =
      ∑ h ∈ range (n+1), if h ≤ i ∧ h ≤ j ∧ i+j ≤ n+h then
        (a^h*b^(i-h)*i.choose h) * (c^(j-h)*d^(n-i-(j-h))*(n-i).choose (j-h)) else 0 := by
  unfold entry
  refine Eq.trans (b := ∑ h ∈ range (i+1), if h ≤ i ∧ h ≤ j ∧ i+j ≤ n+h then
        (a^h*b^(i-h)*i.choose h) * (c^(j-h)*d^(n-i-(j-h))*(n-i).choose (j-h)) else 0) ?_ ?_
  · refine sum_congr rfl fun h hh => ?_
    have hhi := mem_range.mp hh
    split
    next hv =>
      rw [sum_eq_single_of_mem (j-h) (mem_range.mpr (by omega))]
      · exact ite_eq_left (by omega)
      · intro k _ hk
        exact ite_eq_right (by omega)
    next hv =>
      refine sum_eq_zero fun k hk => ?_
      have := mem_range.mp hk
      exact ite_eq_right (by omega)
  · refine sum_subset (range_mono (Nat.succ_le_succ hi)) fun h _ hh => ?_
    rw [mem_range] at hh
    exact ite_eq_right (by omega)

theorem transpose_weight (a b c d : ℂ) (i j : Fin (n+1)) :
    (n.choose i.val : ℂ) * entry n i.val j.val a b c d =
    (n.choose j.val : ℂ) * entry n j.val i.val a c b d := by
  rw [single (Nat.le_of_lt_succ i.isLt), single (Nat.le_of_lt_succ j.isLt), mul_sum,mul_sum]
  refine sum_congr rfl fun h _ => ?_
  split
  next hv =>
    rw [ite_eq_left (by omega), show n-i.val-(j.val-h) = n-j.val-(i.val-h) by omega]
    have hc : (n.choose i.val : ℂ) * i.val.choose h * (n-i.val).choose (j.val-h) =
      (n.choose j.val : ℂ) * j.val.choose h * (n-j.val).choose (i.val-h) := by
      exact_mod_cast four_parts hv.1 hv.2.1 hv.2.2
    linear_combination (a^h*b^(i.val-h)*c^(j.val-h)*d^(n-j.val-(i.val-h)))*hc
  next hv => rw [ite_eq_right (by omega),mul_zero,mul_zero]

theorem adjoint_weight (a b c d : ℂ) (i j : Fin (n+1)) :
    (n.choose i.val : ℂ) * conj (powerMatrix n a b c d i j) =
    (n.choose j.val : ℂ) * powerMatrix n (conj a) (conj c) (conj b) (conj d) j i := by
  simp only [powerMatrix,Matrix.of_apply,entry_map]
  exact transpose_weight _ _ _ _ i j

end
end Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross

#print axioms transpose_weight
#print axioms adjoint_weight
