import OrientIntegrated

/-! Unfold any finite collection of prime bands against dw/w². -/
namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
open Finset MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem band_scale_sum (p : Nat.Primes) (n : ℕ) (a : ℝ) (ha : 0 < a)
    (f : ℝ → ℝ) (h : IntegrableOn f (Set.Ioi (0:ℝ))) :
    (∑ i ∈ range n, ∫ u in Set.Ico a (p.val*a), (p.val:ℝ)^i * f ((p.val:ℝ)^i*u)) =
      ∫ w in Set.Ico a ((p.val:ℝ)^n*a), f w := by
  have hp := (Read366.pgt p).le
  have hb := zero_lt_one.trans_le hp
  have hbase : a ≤ (p.val:ℝ)*a := le_mul_of_one_le_left ha.le hp
  have scale (i : ℕ) :
      (∫ u in Set.Ico a (p.val*a), (p.val:ℝ)^i * f ((p.val:ℝ)^i*u)) =
        ∫ w in ((p.val:ℝ)^i*a)..((p.val:ℝ)^(i+1)*a), f w := by
    have hpi := (pow_pos hb i).ne'
    rw [integral_const_mul,integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hbase,intervalIntegral.integral_comp_mul_left f hpi,
      ← mul_assoc ((p.val:ℝ)^i) (p.val:ℝ) a,← pow_succ,
      smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hpi,one_mul]
  have hint (i : ℕ) (_ : i < n) :
      IntervalIntegrable f volume ((p.val:ℝ)^i*a) ((p.val:ℝ)^(i+1)*a) := by
    rw [intervalIntegrable_iff_integrableOn_Ico_of_le
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp (Nat.le_succ _)) ha.le)]
    exact h.mono_set (fun w hw => (mul_pos (pow_pos hb i) ha).trans_le hw.1)
  simp_rw [scale]
  rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun i => (p.val:ℝ)^i*a) hint,
    pow_zero,one_mul,
    intervalIntegral.integral_of_le (le_mul_of_one_le_left ha.le (one_le_pow₀ hp)),
    ← integral_Ico_eq_integral_Ioc]

theorem int_unfold (p : Nat.Primes) (N : ℕ) (a : ℝ) (ha : 0 < a)
    (F : ℕ → ℝ → ℝ) (h : ∀ r, IntegrableOn (fun w => F r w / w^2) (Set.Ioi (0:ℝ))) :
    (∫ u in Set.Ico a (p.val*a), (∑ r ∈ range N, ∑ i ∈ range (N-r),
      (1/(p.val:ℝ)^(i+r)) * F r ((p.val:ℝ)^i*u)) / u^2) =
    ∑ r ∈ range N, (1/(p.val:ℝ)^r) * ∫ w in Set.Ico a ((p.val:ℝ)^(N-r)*a), F r w / w^2 := by
  have hp := zero_lt_one.trans (Read366.pgt p)
  let f (r : ℕ) (w : ℝ) := F r w / w^2
  let b (r i : ℕ) (u : ℝ) := (p.val:ℝ)^i * f r ((p.val:ℝ)^i*u)
  have eq (r i : ℕ) (u : ℝ) :
      (1/(p.val:ℝ)^(i+r)) * F r ((p.val:ℝ)^i*u) / u^2 =
      (1/(p.val:ℝ)^r) * b r i u := by
    by_cases hu : u = 0
    · simp [hu,b,f]
    rw [pow_add]
    dsimp [b,f]
    field_simp
  have hi (r i : ℕ) (_ : i ∈ range (N-r)) :
      IntegrableOn (b r i) (Set.Ico a (p.val*a)) := by
    have hg := (integrableOn_Ioi_comp_mul_left_iff (f r) 0 (pow_pos hp i)).mpr
      (by rw [mul_zero]; exact h r)
    exact Integrable.const_mul (hg.mono_set (fun u hu => ha.trans_le hu.1)) _
  have hz (r : ℕ) (_ : r ∈ range N) : IntegrableOn
      (fun u => (1/(p.val:ℝ)^r) * ∑ i ∈ range (N-r), b r i u) (Set.Ico a (p.val*a)) :=
    Integrable.const_mul (integrable_finsetSum _ (hi r)) _
  simp_rw [sum_div,eq,← mul_sum]
  rw [integral_finsetSum _ hz]
  apply sum_congr rfl
  intro r _
  rw [integral_const_mul,integral_finsetSum _ (hi r)]
  exact congrArg (fun t => (1/(p.val:ℝ)^r) * t) (band_scale_sum p (N-r) a ha (f r) (h r))

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
#print axioms band_scale_sum
#print axioms int_unfold
