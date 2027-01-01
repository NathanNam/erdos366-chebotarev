import ProgBase
import BandResidual
import PulseMeshAvg

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

open Global366.PulsePNT

def massWeight (M : ℕ) (Y : Profile ℕ) (w : ℝ) := avg M (tableSample Y w) / w^2

def testMoment (M : ℕ) (Y : Profile ℕ) :=
  ∫ w in Set.Ico (1:ℝ) 192, Real.log w * (avg M (tableSample Y w) / w^2)

theorem massWeight_int {M : ℕ} {Y : Profile ℕ} (hg : TableStep M grid Y) :
    IntegrableOn (massWeight M Y) (Set.Ico (1:ℝ) 192) := by
  have h := avg_integrable hg
  rw [show grid.z grid.N = 192 by norm_num [grid]] at h
  exact h

theorem massWeight_value {M : ℕ} {Y : Profile ℕ} (hg : TableStep M grid Y) :
    (∫ w in Set.Ico (1:ℝ) 192, massWeight M Y w) = tableR M Y := by
  have hi (a : ℕ) (ha : a ∈ Ico 1 M) := Mesh.intR (hg a ha) ()
  rw [tableR,avg,← integral_finsetSum _ hi,← integral_div]
  let f := fun v => (∑ a ∈ Ico 1 M, (Y a v : ℝ)/v^2) / ((M:ℝ)-1)
  change _ = ∫ v in Set.Ioi (0:ℝ), f v
  have he : (∫ v in Set.Ioi (0:ℝ), f v) = ∫ v in Set.Ico (1:ℝ) 192, f v := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun _ hv => zero_lt_one.trans_le hv.1)
    intro v hv
    have hn : v ∉ Set.Ico (grid.z 0) (grid.z grid.N) := by
      rw [show grid.z 0 = 1 by norm_num [grid],show grid.z grid.N = 192 by norm_num [grid]]
      exact hv.2
    have hz (a : ℕ) (ha : a ∈ Ico 1 M) : (Y a v:ℝ)/v^2 = 0 := by
      have hh : Y a v = 0 := (hg a ha).off_grid () v hv.1 hn
      simp [hh]
    simp only [f,sum_eq_zero hz,zero_div]
  rw [he]
  apply setIntegral_congr_fun measurableSet_Ico
  intro w _
  simp only [f,massWeight,avg,tableSample,← sum_div,div_right_comm _ (w^2)]

theorem moment_bound {w : ℝ} (hw : w ∈ Set.Ico (1:ℝ) 192) :
    ‖Real.log w‖ ≤ Real.log 192 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hw.1)]
  exact Real.log_le_log (zero_lt_one.trans_le hw.1) hw.2.le

theorem moment_int {M : ℕ} {Y : Profile ℕ} (hg : TableStep M grid Y) :
    IntegrableOn (fun w => Real.log w * massWeight M Y w) (Set.Ico (1:ℝ) 192) := by
  apply (massWeight_int hg).integrable.bdd_mul (c:=Real.log 192) Real.measurable_log.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ico] with w hw
  exact moment_bound hw

def centeredWeight (R w : ℝ) := Global366.PulsePNT.harmonic (R/w) - Real.log R

theorem centeredWeight_measurable (R : ℝ) : Measurable (centeredWeight R) := by
  have hm : Measurable Global366.PulsePNT.harmonic := by
    let g := fun n : ℕ => ∑ i ∈ Icc 0 n, ArithmeticFunction.vonMangoldt i / (i:ℝ)
    have h : Measurable g := measurable_of_countable g
    exact h.comp Nat.measurable_floor
  exact (hm.comp (measurable_const.div measurable_id)).sub measurable_const

theorem centeredWeight_limit (h : ScalarInput) {w : ℝ} (hw : 0 < w) :
    Tendsto (fun R => centeredWeight R w) atTop (𝓝 (-Real.eulerMascheroniConstant - Real.log w)) := by
  unfold ScalarInput at h
  have ht : Tendsto (fun R : ℝ => R/w) atTop atTop := tendsto_id.atTop_div_const hw
  apply ((h.comp ht).sub_const (Real.log w)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  simp only [Function.comp_apply,centeredWeight,Real.log_div hR.ne' hw.ne']
  ring

theorem centeredWeight_bound (h : ScalarInput) :
    ∀ᶠ R : ℝ in atTop, ∀ w ∈ Set.Ico (1:ℝ) 192,
      ‖centeredWeight R w‖ ≤ ‖-Real.eulerMascheroniConstant‖ + 1 + Real.log 192 := by
  unfold ScalarInput at h
  obtain ⟨A,hA⟩ := eventually_atTop.1
    (h.norm.eventually (gt_mem_nhds (lt_add_one ‖-Real.eulerMascheroniConstant‖)))
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (A * 192)] with R hr hR
  intro w hw
  have hw' : 0 < w := zero_lt_one.trans_le hw.1
  have hwr : A ≤ R/w := ((le_div_iff₀ (by norm_num : (0:ℝ) < 192)).mpr hR).trans
    (div_le_div_of_nonneg_left hr.le hw' hw.2.le)
  have he : centeredWeight R w = Global366.PulsePNT.harmonic (R/w) - Real.log (R/w) - Real.log w := by
    rw [centeredWeight,Real.log_div hr.ne' hw'.ne']
    ring
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add (hA _ hwr).le (moment_bound hw))

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms massWeight
#print axioms testMoment
#print axioms massWeight_int
#print axioms massWeight_value
#print axioms moment_bound
#print axioms moment_int
#print axioms centeredWeight
#print axioms centeredWeight_measurable
#print axioms centeredWeight_limit
#print axioms centeredWeight_bound
