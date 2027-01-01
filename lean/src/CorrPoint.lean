import CorrLogGrid
import CorrCellsTable
import CorrCut
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {M a b : ℕ} {X Y : Profile ℕ} {u R : ℝ}

def SmallAt (X : Profile ℕ) (a : ℕ) : Prop :=
  (∀ t : ℝ, 0 < t → X a t ≤ 1) ∧ (∀ t : ℝ, 0 < t → t < 1 → X a t = 0)

def CommonCuts (M : ℕ) (X Y : Profile ℕ) : Prop :=
  ∀ R : ℝ, 192 ≤ R → ∃ D : Mesh, TableStep M D (trim R X) ∧ TableStep M D (trim R Y)

theorem SmallAt.cut (h : SmallAt X a) (R : ℝ) : SmallAt (trim R X) a := by
  constructor
  · intro t ht
    unfold trim
    split
    · exact h.1 t ht
    · exact Nat.zero_le _
  · intro t ht hlt
    simp [trim,h.2 t ht hlt]

theorem small_pulse (d : Pulse M) (a : ℕ) : SmallAt (fullPulse d) a := by
  constructor
  · exact fun _ _ => truncated_binary _ _ _ _ _ _ _
  · intro t ht hlt
    simp [fullPulse,pulseTable,truncatedAt,Set.mem_Ico,not_le.mpr hlt]

theorem small_test (s : ℕ → ℝ → Prop) (hs : TableStep M grid (tableBit s))
    (ha : a ∈ Ico 1 M) : SmallAt (tableBit s) a := by
  constructor
  · intro t ht
    unfold tableBit
    split <;> simp
  · intro t ht hlt
    apply (hs a ha).off_grid () t ht
    intro h
    have hh := h.1
    rw [show grid.z 0 = 1 by norm_num [grid]] at hh
    exact hlt.not_ge hh

def unitCap (u : ℝ) := (Set.Ioc 0 (min 1 u)).indicator (fun _ => (1:ℝ))

theorem cap_integrable (u : ℝ) : Integrable (unitCap u) := by
  unfold unitCap
  rw [integrable_indicator_iff measurableSet_Ioc]
  exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

theorem product_cap (hx : SmallAt X a) (hy : SmallAt Y b) (hu : 0 < u) {t : ℝ} (ht : 0 < t) :
    ‖(X a (1/t):ℝ) * (Y b (u/t):ℝ)‖ ≤ unitCap u t := by
  have ht1 := one_div_pos.mpr ht
  have htu := div_pos hu ht
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  unfold unitCap
  by_cases h : t ≤ min 1 u
  · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨ht,h⟩)]
    exact (mul_le_of_le_one_right (by positivity) (by exact_mod_cast hy.1 _ htu)).trans
      (by exact_mod_cast hx.1 _ ht1)
  · rw [Set.indicator_of_notMem (fun hh => h hh.2)]
    rcases lt_or_ge 1 t with h1|h1
    · rw [hx.2 _ ht1 ((div_lt_one ht).mpr h1),Nat.cast_zero,zero_mul]
    · have h2 : u < t := lt_of_not_ge (fun h2 => h (le_min h1 h2))
      rw [hy.2 _ htu ((div_lt_one ht).mpr h2),Nat.cast_zero,mul_zero]

theorem physical_tendsto (hx : SmallAt X a) (hy : SmallAt Y b) (ha : a ∈ Ico 1 M)
    (hb : b ∈ Ico 1 M) (hxy : CommonCuts M X Y) (hu : 0 < u) :
    Tendsto (fun R : ℝ => physical (trim R X) (trim R Y) a b u) atTop
      (𝓝 (physical X Y a b u)) := by
  unfold physical
  refine tendsto_integral_filter_of_dominated_convergence (unitCap u) ?_ ?_
    (cap_integrable u).integrableOn ?_
  · filter_upwards [eventually_ge_atTop (192:ℝ)] with R hR
    obtain ⟨D,hD,hD'⟩ := hxy R hR
    exact (corr_table_integrable hD hD' ha hb hu).aestronglyMeasurable
  · filter_upwards with R
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact product_cap (hx.cut R) (hy.cut R) hu ht
  · filter_upwards with t
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (1/t),eventually_gt_atTop (u/t)] with R h1 h2
    simp only [trim,ite_eq_left h1,ite_eq_left h2]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms SmallAt.cut
#print axioms small_pulse
#print axioms small_test
#print axioms cap_integrable
#print axioms product_cap
#print axioms physical_tendsto
