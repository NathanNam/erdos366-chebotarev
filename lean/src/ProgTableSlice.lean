import ProgTableInt

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ} {D : Mesh} {X Y : Profile ℕ}

theorem upShift_zero (h : D.z 0 = 1) (hx : TableStep M D X)
    (Y : Profile ℕ) (p : Nat.Primes) (r : ℕ) {v : ℝ} (hv : 0 < v)
    (hlt : v < (p.val:ℝ)^(r+1)) :
    upShift M X Y p r v = 0 := by
  have hpos := hv.trans hlt
  have hz (a : ℕ) (ha : a ∈ Ico 1 M) :
      tableSample X (v / (p.val:ℝ)^(r+1)) a = 0 := by
    have ho : v / (p.val:ℝ)^(r+1) ∉ Set.Ico (D.z 0) (D.z D.N) := by
      rw [h]
      exact fun hv' => (div_lt_one hpos).mpr hlt |>.not_ge hv'.1
    rw [tableSample,(hx a ha).off_grid () _ (div_pos hv hpos) ho,Nat.cast_zero]
  unfold upShift along avg
  split
  · rw [sum_eq_zero hz,zero_div,zero_mul]
  · rw [sum_eq_zero (fun a ha => mul_eq_zero_of_right _ (hz a ha)),zero_div]

def pairShift (M : ℕ) (X Y : Profile ℕ) (p : Nat.Primes) (r : ℕ) (v : ℝ) :=
  (upShift M X Y p r v + upShift M Y X p r v) / v^2

theorem pairShift_int (hm : M.Prime) (hx : TableStep M D X) (hy : TableStep M D Y)
    (p : Nat.Primes) (r : ℕ) :
    IntegrableOn (pairShift M X Y p r) (Set.Ico (1:ℝ) (D.z D.N)) := by
  have hi := (upShift_int hm hx hy p r).add (upShift_int hm hy hx p r)
  unfold pairShift
  simp only [add_div]
  exact hi.mono_set (fun _ hv => zero_lt_one.trans_le hv.1)

theorem slice_succ (h : D.z 0 = 1) (hx : TableStep M D X) (hy : TableStep M D Y)
    (p : Nat.Primes) (r : ℕ) :
    tableSlice M D X Y p (r+1) =
      ∫ v in Set.Ico (1:ℝ) (D.z D.N), pairShift M X Y p r v := by
  let q := (p.val:ℝ)^(r+1)
  let f := pairShift M X Y p r
  have hq : 1 ≤ q := one_le_pow₀ (Read366.pgt p).le
  have hpos := zero_lt_one.trans_le hq
  have hz : (∫ v in Set.Ico (1:ℝ) (D.z D.N), f v) = ∫ v in Set.Ico q (D.z D.N), f v := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ico
      (Set.Ico_subset_Ico hq le_rfl)
    rintro v ⟨hv,hn⟩
    have hlt : v < q := lt_of_not_ge (fun t => hn ⟨t,hv.2⟩)
    have h0 := zero_lt_one.trans_le hv.1
    unfold f pairShift
    rw [upShift_zero h hx Y p r h0 hlt,
      upShift_zero h hy X p r h0 hlt,add_zero,zero_div]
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
    intro w hw'
    simp only [kernel,Nat.succ_ne_zero,ite_false,f,pairShift,upShift]
    have he : (p.val:ℝ)^(r+1)*w / (p.val:ℝ)^(r+1) = w := mul_div_cancel_left₀ w hpos.ne'
    rw [he]
    change 1/q * (_ / w^2) = q * (_ / (q*w)^2)
    have hw : 0 < w := zero_lt_one.trans_le hw'.1
    field_simp
    rfl
  · have hb : D.z D.N / q ≤ 1 := (div_le_one hpos).mpr (le_of_not_ge hqX)
    rw [Set.Ico_eq_empty_of_le hb,Set.Ico_eq_empty_of_le (le_of_not_ge hqX)]
    simp

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms upShift_zero
#print axioms pairShift
#print axioms pairShift_int
#print axioms slice_succ
