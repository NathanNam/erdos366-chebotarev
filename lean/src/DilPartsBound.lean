import DilBase
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Filter MeasureTheory Set
open scoped Classical Topology Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
variable {p : ℝ → ℂ} {C x : ℝ}

theorem prim_cont_closed (hp : GoodShift p C) : ContinuousOn (prim p) (Ici 0) := by
  intro t ht
  have h : 0 ≤ t+1 := by have : 0 ≤ t := ht; linarith
  have hc := intervalIntegral.continuousOn_primitive_interval'
    (hp.int 0 (t+1) le_rfl h) left_mem_uIcc
  rw [uIcc_of_le h] at hc
  have ht1 : t < t+1 := by linarith
  exact (hc t ⟨ht,ht1.le⟩).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin _ (Iic_mem_nhds ht1))

theorem shift_meas (hp : GoodShift p C) (hx : 0 < x) :
    AEStronglyMeasurable p (volume.restrict (Ioi x)) := by
  have he : Ioi x = ⋃ n : ℕ, Ioc x (n:ℝ) := by
    ext t
    simp only [mem_Ioi,mem_iUnion,mem_Ioc]
    exact ⟨fun h => ⟨⌈t⌉₊,h,Nat.le_ceil _⟩, fun ⟨_,h,_⟩ => h⟩
  rw [he,aestronglyMeasurable_iUnion_iff]
  exact fun n => (hp.int x n hx.le (Nat.cast_nonneg _)).1.aestronglyMeasurable

theorem cell_tail_int (hp : GoodShift p C) (hb : ∀ v : ℝ, 0 < v → ‖p v‖ ≤ 1)
    (hx : 0 < x) : IntegrableOn (fun v : ℝ => p v / (v:ℂ)^2) (Ioi x) := by
  refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hx)
    (((shift_meas hp hx).aemeasurable.div (by fun_prop)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hv0 := hx.trans hv
  rw [norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg hv0.le,
    Real.rpow_neg hv0.le,Real.rpow_two,← one_div]
  exact div_le_div_of_nonneg_right (hb _ hv0) (sq_nonneg _)

theorem cell_tail_cont (hp : GoodShift p C) (hb : ∀ v : ℝ, 0 < v → ‖p v‖ ≤ 1) :
    ContinuousOn (cellTail p) (Ioi 0) := by
  intro t ht
  have h := half_lt_self (show 0 < t from ht)
  have hc := (cell_tail_int hp hb (half_pos ht)).continuousOn_Ici_primitive_Ioi
  exact (hc t h.le).mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds h))

theorem cube_tail (hx : 0 < x) :
    IntegrableOn (fun v : ℝ => (v^3)⁻¹) (Ioi x) ∧
    (∫ v : ℝ in Ioi x, (v^3)⁻¹) = 1/(2*x^2) := by
  have h : (-3:ℝ) < -1 := by norm_num
  have he : EqOn (fun v : ℝ => (v^3)⁻¹) (fun v => v ^ (-3:ℝ)) (Ioi x) := by
    intro t ht
    change (t^3)⁻¹ = t ^ (-3:ℝ)
    rw [Real.rpow_neg (hx.trans ht).le,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  refine ⟨(integrableOn_Ioi_rpow_of_lt h hx).congr_fun he.symm measurableSet_Ioi,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi he,integral_Ioi_rpow_of_lt h hx,
    show (-3:ℝ)+1 = -2 by norm_num,Real.rpow_neg hx.le,Real.rpow_two]
  ring

theorem cube_tail_C (hx : 0 < x) :
    IntegrableOn (fun v : ℝ => ((v:ℂ)^3)⁻¹) (Ioi x) ∧
    (∫ v : ℝ in Ioi x, ((v:ℂ)^3)⁻¹) = 1/(2*(x:ℂ)^2) := by
  have hi : IntegrableOn (fun v : ℝ => (((v^3)⁻¹:ℝ):ℂ)) (Ioi x) := (cube_tail hx).1.integrable.ofReal
  have he := integral_complex_ofReal (f := fun v : ℝ => (v^3)⁻¹)
    (μ := volume.restrict (Ioi x))
  rw [(cube_tail hx).2] at he
  simpa only [Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_mul,Complex.ofReal_ofNat] using And.intro hi he

theorem prim_tail (hp : GoodShift p C) (hx : 0 < x) :
    IntegrableOn (fun v : ℝ => prim p v / (v:ℂ)^3) (Ioi x) ∧
    ‖∫ v : ℝ in Ioi x, prim p v / (v:ℂ)^3‖ ≤ C / (2*x^2) := by
  have hme := ((prim_cont_closed hp).mono (show Ioi x ⊆ Ici 0 from fun _ hv => (hx.trans hv).le)).aestronglyMeasurable
    (μ := volume) measurableSet_Ioi
  have hle : ∀ᵐ v : ℝ ∂volume.restrict (Ioi x),
      ‖prim p v / (v:ℂ)^3‖ ≤ C * (v^3)⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv0 := hx.trans hv
    rw [norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg hv0.le,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right ((hp.bound _ hv0.le).trans
      (mul_le_of_le_one_right hp.nonneg (min_le_right _ _))) (by positivity)
  have hi := (cube_tail hx).1.integrable.const_mul C
  refine ⟨hi.mono' (hme.aemeasurable.div (by fun_prop)).aestronglyMeasurable hle, (norm_integral_le_of_norm_le hi hle).trans_eq ?_⟩
  rw [integral_const_mul,(cube_tail hx).2,← mul_div_assoc,mul_one]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms prim_cont_closed
#print axioms shift_meas
#print axioms cell_tail_int
#print axioms cell_tail_cont
#print axioms cube_tail
#print axioms cube_tail_C
#print axioms prim_tail
