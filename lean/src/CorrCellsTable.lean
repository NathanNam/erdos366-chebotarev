import CorrCellsSample

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
open GainLink.Packet Finset Filter MeasureTheory Spectral93
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace Corr
open BandArch

variable {M a b : ℕ} {D : Mesh} {X Y : Profile ℕ}
variable (hx : TableStep M D X) (hy : TableStep M D Y)
  (ha : a ∈ Ico 1 M) (hb : b ∈ Ico 1 M) {u : ℝ} (hu : 0 < u)
include hx hy ha hb hu

theorem sample_match : Set.EqOn
    (fun t : ℝ => fn D (tableGrid D X a) t * fn D (tableGrid D Y b) (t/u))
    (fun t : ℝ => (X a (1/t):ℝ) * (Y b (u/t):ℝ)) (Set.Ioi (0:ℝ)) := by
  intro t ht
  have ht' : 0 < t := ht
  dsimp only
  rw [fn_table hx ha ht',fn_table hy hb (div_pos ht' hu), one_div_div]

theorem corr_table_integrable :
    IntegrableOn (fun t : ℝ => (X a (1/t):ℝ) * (Y b (u/t):ℝ)) (Set.Ioi (0:ℝ)) := by
  rw [← integrableOn_congr_fun (sample_match hx hy ha hb hu) measurableSet_Ioi]
  exact (corr_integral D _ _ hu).1.integrableOn

theorem corr_table :
    corr D (tableGrid D X a) (tableGrid D Y b) u =
      ∫ t in Set.Ioi (0:ℝ), (X a (1/t):ℝ) * (Y b (u/t):ℝ) := by
  rw [← (corr_integral D _ _ hu).2,
    ← setIntegral_congr_fun measurableSet_Ioi (sample_match hx hy ha hb hu)]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  rw [fn_zero _ _ (le_of_not_gt ht), zero_mul]

end Corr
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms sample_match
#print axioms corr_table_integrable
#print axioms corr_table
