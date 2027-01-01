import ProgMassLayer

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ} {D : Mesh} {X Y : Profile ℕ}

open scoped ArithmeticFunction.vonMangoldt
open Global366.PulsePNT

theorem inLayer_eq {v : ℝ} (hv : 0 < v) (M : ℕ) (Y : Profile ℕ) (q : ℕ) :
    Λ q * avg M (tableSample Y (v/q)) / v^2 = inLayer M Y q v := by
  by_cases hq : q = 0
  · simp [inLayer,hq]
  have hp : 0 < (q:ℝ) := by positivity
  rw [inLayer,meanDensity]
  field_simp

theorem kernel_layers (hm : M.Prime) (hy : TableStep M grid Y) {v R : ℝ}
    (hv : 0 < v) (hlt : v ≤ R) :
    meanKernel M Y v = ∑ q ∈ range (⌊R⌋₊+1), inLayer M Y q v := by
  unfold meanKernel mangoldtResponse avg
  rw [sum_comm,sum_div,sum_div]
  have he : (∑ q ∈ range (⌊v⌋₊+1), inLayer M Y q v) =
      ∑ q ∈ range (⌊R⌋₊+1), inLayer M Y q v := by
    refine sum_subset (range_mono (Nat.succ_le_succ (Nat.floor_mono hlt))) ?_
    intro q _ hq
    have hq' : ⌊v⌋₊ < q := by rw [mem_range] at hq; omega
    have hlt' : v < (q:ℝ) := (Nat.floor_lt hv.le).mp hq'
    have hp := hv.trans hlt'
    have ho : v / (q:ℝ) ∉ Set.Ico (1:ℝ) 192 := fun h => ((div_lt_one hp).mpr hlt').not_ge h.1
    rw [inLayer,meanDensity_off hy (div_pos hv hp) ho,mul_zero]
  rw [← he]
  apply sum_congr rfl
  intro q _
  have hh := column_mean hm q (tableSample Y (v/q))
  unfold avg at hh
  rw [← mul_sum,mul_div_assoc,hh,← inLayer_eq hv]
  rfl

theorem harmonic_layers (M : ℕ) (Y : Profile ℕ) {R w : ℝ}
    (hR : 0 ≤ R) (hw : 1 ≤ w) :
    harmonic (R/w) * meanDensity M Y w =
      ∑ q ∈ range (⌊R⌋₊+1), outLayer M Y R q w := by
  have hp := zero_lt_one.trans_le hw
  rw [Global366.PulsePNT.harmonic,← Nat.range_succ_eq_Icc_zero,sum_mul]
  let S := range (⌊R/w⌋₊+1)
  have hs : S ⊆ range (⌊R⌋₊+1) :=
    range_mono (Nat.succ_le_succ (Nat.floor_mono (div_le_self hR hw)))
  have hh (q : ℕ) (hq : 0 < q) :
      w ∈ Set.Iic (R/(q:ℝ)) ↔ q ∈ S := by
    unfold S
    rw [Set.mem_Iic,le_div_iff₀ (by positivity),mem_range,Nat.lt_succ_iff,
      Nat.le_floor_iff (div_nonneg hR hp.le),le_div_iff₀ hp,mul_comm]
  rw [← sum_subset hs (f:=fun q => outLayer M Y R q w) (by
    intro q _ hq
    by_cases h : q = 0
    · simp [outLayer,h]
    rw [outLayer, Set.indicator_of_notMem (mt (hh q (Nat.pos_of_ne_zero h)).mp hq),mul_zero])]
  apply sum_congr rfl
  intro q hq
  by_cases h : q = 0
  · simp [outLayer,h]
  rw [outLayer,Set.indicator_of_mem ((hh q (Nat.pos_of_ne_zero h)).mpr hq)]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms inLayer_eq
#print axioms kernel_layers
#print axioms harmonic_layers
