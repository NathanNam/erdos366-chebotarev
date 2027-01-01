import PulseMeshKernel

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open GainLink.Packet Finset Filter
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Reflection
variable {M : ℕ}

open MeasureTheory
variable {D : Mesh}

def dWindow (q v : ℝ) :=
  (if q ≤ v then (1:ℝ) else 0) - (if q ≤ v/2 then (1:ℝ) else 0)

theorem unit_slice_zero (hM : M.Prime) (h : D.z 0 = 1) (X : Profile ℕ) (p : Nat.Primes) :
    tableSlice M D X (tableBit unitBand) p 0 = 0 := by
  rw [tableSlice,h,pow_zero,one_div,inv_one,one_mul]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro w hw
  simp [unit_kernel hM p 0 _ w hw.1]

theorem unit_slice (hM : M.Prime) (h : D.z 0 = 1)
    (X : Profile ℕ) (p : Nat.Primes) (r : ℕ) :
    tableSlice M D X (tableBit unitBand) p (r+1) =
      ∫ v in Set.Ico (1:ℝ) (D.z D.N), dWindow ((p.val:ℝ)^(r+1)) v *
        (avg M (tableSample X v) / v^2) := by
  let q := (p.val:ℝ)^(r+1)
  let f := fun v => dWindow q v * (avg M (tableSample X v) / v^2)
  have hq : 1 ≤ q := one_le_pow₀ (Read366.pgt p).le
  have hpos := zero_lt_one.trans_le hq
  have hz : (∫ v in Set.Ico (1:ℝ) (D.z D.N), f v) = ∫ v in Set.Ico q (D.z D.N), f v := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ico
      (Set.Ico_subset_Ico hq le_rfl)
    rintro v ⟨hv,hn⟩
    have hlt : v < q := lt_of_not_ge (fun t => hn ⟨t,hv.2⟩)
    have hlt' : v/2 < q := by linarith
    simp [f,dWindow,not_le.mpr hlt,not_le.mpr hlt']
  rw [tableSlice,h,hz]
  by_cases hqX : q ≤ D.z D.N
  · have hb : 1 ≤ D.z D.N / q := (one_le_div hpos).mpr hqX
    have sc : (∫ w in Set.Ico 1 (D.z D.N / q), q * f (q*w)) =
        ∫ v in Set.Ico q (D.z D.N), f v := by
      rw [integral_const_mul,integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le hb,
        intervalIntegral.integral_comp_mul_left f hpos.ne',mul_one,mul_div_cancel₀ _ hpos.ne',
        smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hpos.ne',one_mul,
        intervalIntegral.integral_of_le hqX,integral_Ico_eq_integral_Ioc]
    rw [← sc,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ico
    intro w hw
    have h1 : q ≤ q*w := le_mul_of_one_le_right hpos.le hw.1
    have h2 : q ≤ q*w/2 ↔ 2 ≤ w := by
      rw [le_div_iff₀ (by norm_num),mul_le_mul_iff_right₀ hpos]
    have hw' := zero_lt_one.trans_le hw.1
    simp only [unit_kernel hM p (r+1) _ w hw.1, Nat.succ_pos,true_and,f,dWindow,ite_eq_left h1,h2]
    by_cases hw2 : w < 2
    · rw [ite_eq_left hw2,ite_eq_right (not_le.mpr hw2),sub_zero,one_mul]
      change 1/q * (avg M (tableSample X (q*w)) / w^2) = _
      field_simp
    · simp [hw2,le_of_not_gt hw2]
  · have hb : D.z D.N / q ≤ 1 := (div_le_one hpos).mpr (le_of_not_ge hqX)
    rw [Set.Ico_eq_empty_of_le hb,Set.Ico_eq_empty_of_le (le_of_not_ge hqX)]
    simp

end Reflection
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
#print axioms unit_slice_zero
#print axioms unit_slice
