import PulseMeshDisplacement
import BriefMeasure

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open GainLink.Packet Finset Filter
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Reflection
variable {M : ℕ}

open MeasureTheory Chebyshev
variable {D : Mesh} {X : Profile ℕ}

theorem unit_R (hM : M.Prime) : tableR M (tableBit unitBand) = 1/2 := by
  have he (a : ℕ) : (∫ v in Set.Ioi (0:ℝ), (tableBit unitBand a v : ℝ)/v^2) =
      (1:ℝ)/2 := by
    calc
      _ = ∫ v in Set.Ico (1:ℝ) 2, (tableBit unitBand a v : ℝ)/v^2 := by
        apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
          (fun _ hv => zero_lt_one.trans_le hv.1)
        intro v hv
        rw [tableBit,ite_eq_right (show ¬ unitBand a v from hv.2),Nat.cast_zero,zero_div]
      _ = ∫ v in Set.Ico (1:ℝ) 2, (1:ℝ)/v^2 := by
        apply setIntegral_congr_fun measurableSet_Ico
        intro v hv
        dsimp only
        rw [tableBit,ite_eq_left (show unitBand a v from hv),Nat.cast_one]
      _ = _ := by
        have ht := (Global366.Fixed.length_cell 1 1 (by decide)).2
        norm_num at ht ⊢
        exact ht
  simp only [tableR,he,avg_flat hM]

theorem tableB_avg_integrable (h : D.z 0 = 1) (hx : TableStep M D X) :
    IntegrableOn (fun v => avg M (tableSample X v) / v) (Set.Ico (1:ℝ) (D.z D.N)) := by
  have hi (a : ℕ) (ha : a ∈ Ico 1 M) := Mesh.intB (hx a ha) ()
  have hi' := (integrable_finsetSum _ hi).div_const ((M:ℝ)-1)
  have h0 : 0 < (1:ℝ) := h ▸ D.positive
  refine (hi'.mono_measure (Measure.restrict_mono
    (show Set.Ico (1:ℝ) (D.z D.N) ⊆ Set.Ioi (0:ℝ) from
      fun _ hv => h0.trans_le hv.1) le_rfl)).congr ?_
  filter_upwards with v
  simp only [avg,tableSample,← sum_div,div_right_comm _ v]

theorem tableB_avg (h : D.z 0 = 1) (hx : TableStep M D X) :
    tableB M X = ∫ v in Set.Ico (1:ℝ) (D.z D.N), avg M (tableSample X v) / v := by
  have hi (a : ℕ) (ha : a ∈ Ico 1 M) := Mesh.intB (hx a ha) ()
  rw [tableB,avg,← integral_finsetSum _ hi,← integral_div]
  let f := fun v => (∑ a ∈ Ico 1 M, (X a v : ℝ)/v) / ((M:ℝ)-1)
  change (∫ v in Set.Ioi (0:ℝ), f v) = _
  calc
    _ = ∫ v in Set.Ico (1:ℝ) (D.z D.N), f v := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        (fun _ hv => zero_lt_one.trans_le hv.1)
      intro v hv
      have hn := hv.2
      rw [← h] at hn
      have hz (a : ℕ) (ha : a ∈ Ico 1 M) : (X a v:ℝ)/v = 0 := by
        have hh : X a v = 0 := (hx a ha).off_grid () v hv.1 hn
        simp [hh]
      simp only [f,sum_eq_zero hz,zero_div]
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ico
      intro v _
      simp only [f,avg,tableSample,← sum_div,div_right_comm _ v]

theorem unit_contact_integrable (_hM : M.Prime) (h : D.z 0 = 1) (hx : TableStep M D X) :
    IntegrableOn (fun v => (ψ v - ψ (v/2)) * (avg M (tableSample X v) / v^2))
      (Set.Ico (1:ℝ) (D.z D.N)) := by
  have hmeas : Measurable (fun v => ψ v - ψ (v/2)) :=
    psi_mono.measurable.sub (psi_mono.measurable.comp (by fun_prop : Measurable (fun v : ℝ => v/2)))
  refine Integrable.bdd_mul (avg_integrable hx) hmeas.aestronglyMeasurable
    (c:= ψ (D.z D.N)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with v hv
  have hv' : 0 < v := (show 0 < (1:ℝ) from h ▸ D.positive).trans_le hv.1
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (psi_mono (half_le_self hv'.le)))]
  exact (sub_le_self _ (psi_nonneg _)).trans (psi_mono hv.2.le)

end Reflection
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
#print axioms unit_R
#print axioms tableB_avg_integrable
#print axioms tableB_avg
#print axioms unit_contact_integrable
