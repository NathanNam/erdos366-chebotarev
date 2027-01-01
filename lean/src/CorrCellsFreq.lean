import CorrCellsTable

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
open GainLink.Packet Finset Filter MeasureTheory Spectral93
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace Corr
open BandArch

theorem inv_jacobian (f g : ℝ → ℝ) (u : ℝ) :
    Set.EqOn
      (fun v : ℝ => (|(-1:ℝ)| * v ^ ((-1:ℝ)-1)) •
        (f (1/(v ^ (-1:ℝ))) * g (u/(v ^ (-1:ℝ)))))
      (fun v : ℝ => f v * g (u*v) / v^2) (Set.Ioi (0:ℝ)) := by
  intro v hv
  have hv' : 0 < v := hv
  dsimp only
  rw [show ((-1:ℝ)-1) = -(2:ℝ) by norm_num,Real.rpow_neg hv'.le,
    Real.rpow_two, Real.rpow_neg_one,one_div,inv_inv,div_inv_eq_mul,
    abs_neg,abs_one,one_mul,smul_eq_mul,div_eq_mul_inv,mul_comm]

variable {M a b : ℕ} {D : Mesh} {X Y : Profile ℕ}
variable (hx : TableStep M D X) (hy : TableStep M D Y)
  (ha : a ∈ Ico 1 M) (hb : b ∈ Ico 1 M) {u : ℝ} (hu : 0 < u)
include hx hy ha hb hu

theorem corr_freq_integrable :
    IntegrableOn (fun v : ℝ => (X a v:ℝ) * (Y b (u*v):ℝ) / v^2) (Set.Ioi (0:ℝ)) := by
  rw [← integrableOn_congr_fun (inv_jacobian (fun v => (X a v:ℝ))
    (fun v => (Y b v:ℝ)) u) measurableSet_Ioi]
  exact (integrableOn_Ioi_comp_rpow_iff (fun t : ℝ => (X a (1/t):ℝ) * (Y b (u/t):ℝ))
      (by norm_num : (-1:ℝ) ≠ 0)).mpr (corr_table_integrable hx hy ha hb hu)

theorem corr_freq :
    corr D (tableGrid D X a) (tableGrid D Y b) u =
      ∫ v in Set.Ioi (0:ℝ), (X a v:ℝ) * (Y b (u*v):ℝ) / v^2 := by
  rw [corr_table hx hy ha hb hu,← integral_comp_rpow_Ioi
    (fun t : ℝ => (X a (1/t):ℝ) * (Y b (u/t):ℝ)) (by norm_num : (-1:ℝ) ≠ 0)]
  exact setIntegral_congr_fun measurableSet_Ioi
    (inv_jacobian (fun v => (X a v:ℝ)) (fun v => (Y b v:ℝ)) u)

end Corr
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms inv_jacobian
#print axioms corr_freq_integrable
#print axioms corr_freq
