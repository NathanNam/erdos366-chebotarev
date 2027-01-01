import CorrCellsFreq
import CorrLogGrid

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
open GainLink.Packet Finset Filter MeasureTheory Spectral93
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace Corr
open BandArch

theorem physical_freq (X Y : Profile ℕ) (a b : ℕ) (u : ℝ) :
    physical X Y a b u =
      ∫ v in Set.Ioi (0:ℝ), (X a v:ℝ) * (Y b (u*v):ℝ) / v^2 := by
  rw [physical,← integral_comp_rpow_Ioi
    (fun t : ℝ => (X a (1/t):ℝ) * (Y b (u/t):ℝ)) (by norm_num : (-1:ℝ) ≠ 0)]
  exact setIntegral_congr_fun measurableSet_Ioi
    (inv_jacobian (fun v => (X a v:ℝ)) (fun v => (Y b v:ℝ)) u)

theorem physical_freq_integrable_iff (X Y : Profile ℕ) (a b : ℕ) (u : ℝ) :
    IntegrableOn (fun t : ℝ => (X a (1/t):ℝ) * (Y b (u/t):ℝ)) (Set.Ioi (0:ℝ)) ↔
    IntegrableOn (fun v : ℝ => (X a v:ℝ) * (Y b (u*v):ℝ) / v^2) (Set.Ioi (0:ℝ)) := by
  rw [← integrableOn_congr_fun (inv_jacobian (fun v => (X a v:ℝ))
    (fun v => (Y b v:ℝ)) u) measurableSet_Ioi]
  exact (integrableOn_Ioi_comp_rpow_iff (fun t : ℝ => (X a (1/t):ℝ) * (Y b (u/t):ℝ))
      (by norm_num : (-1:ℝ) ≠ 0)).symm

def axis (X : Profile ℕ) (a : ℕ) (w : ℝ) := Real.exp (-w/2) * (X a (Real.exp w) : ℝ)

theorem axis_product (X Y : Profile ℕ) (a b : ℕ) (t w : ℝ) :
    Real.exp w • ((X a (Real.exp w) : ℝ) * (Y b (Real.exp (-t) * Real.exp w) : ℝ)
      / Real.exp w ^ 2) = Real.exp (-t/2) * (axis X a w * axis Y b (w-t)) := by
  have h1 : Real.exp (-t/2) * Real.exp (-w/2) * Real.exp (-(w-t)/2) = (Real.exp w)⁻¹ := by
    rw [← Real.exp_add,← Real.exp_add,show -t/2 + -w/2 + -(w-t)/2 = -w by ring,Real.exp_neg]
  unfold axis
  rw [← Real.exp_add,show -t+w=w-t by ring,smul_eq_mul]
  calc
    _ = (Real.exp w)⁻¹ * (X a (Real.exp w):ℝ) * (Y b (Real.exp (w-t)):ℝ) := by
      field_simp
    _ = _ := by rw [← h1]; ring

theorem physical_axis (X Y : Profile ℕ) (a b : ℕ) (t : ℝ) :
    physical X Y a b (Real.exp (-t)) =
      Real.exp (-t/2) * ∫ w : ℝ, axis X a w * axis Y b (w-t) := by
  rw [physical_freq,← integral_comp_exp
    (fun v : ℝ => (X a v:ℝ) * (Y b (Real.exp (-t)*v):ℝ) / v^2)]
  simp_rw [axis_product,integral_const_mul]

theorem axis_integrable_iff (X Y : Profile ℕ) (a b : ℕ) (t : ℝ) :
    IntegrableOn (fun r : ℝ => (X a (1/r):ℝ) * (Y b (Real.exp (-t)/r):ℝ))
      (Set.Ioi (0:ℝ)) ↔ Integrable (fun w : ℝ => axis X a w * axis Y b (w-t)) := by
  rw [physical_freq_integrable_iff,← integrable_comp_exp]
  simp_rw [axis_product]
  exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (Real.exp_ne_zero (-t/2))) (fun w : ℝ => axis X a w * axis Y b (w-t))

end Corr
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms physical_freq
#print axioms physical_freq_integrable_iff
#print axioms axis_product
#print axioms physical_axis
#print axioms axis_integrable_iff
