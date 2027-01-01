import BandArchUnit

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
open GainLink.Packet Finset Filter MeasureTheory Spectral93
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4100000

namespace BandArch
variable {D E : Mesh} {i j M : ℕ}

def rawPulse (d : Pulse M) (a : ℕ) (u : ℝ) := (pulseTable d (u+1) a u : ℝ)

theorem pulse_samples {Y : ℝ} {d : Pulse M} {a : ℕ} (ha : a ∈ Ico 1 M)
    (hD : D.z D.N = Y) (ht : TableStep M D (pulseTable d Y)) :
    samplesOn D (tableGrid D (pulseTable d Y) a) (rawPulse d a) := by
  intro i hi t h
  have hY : t < Y := lt_of_lt_of_le h.2 ((zend D hi).trans hD.le)
  unfold tableGrid rawPulse
  rw [← (ht a ha).on_cell () i hi t h]
  simp only [pulseTable,truncatedAt,Set.mem_Ico,hY,lt_add_one,and_true]

theorem pulse_range (D : Mesh) (d : Pulse M) (Y : ℝ) (a i : ℕ) (_hi : i < D.N) :
    0 ≤ tableGrid D (pulseTable d Y) a i ∧ tableGrid D (pulseTable d Y) a i ≤ 1 := by
  unfold tableGrid pulseTable
  exact ⟨by positivity,by exact_mod_cast truncated_binary _ _ _ _ _ _ _⟩

theorem band_samples {a : ℕ} (ha : a ∈ Ico 1 M) (ht : TableStep M D (tableBit unitBand)) :
    samplesOn D (tableGrid D (tableBit unitBand) a) lowBand := by
  intro i hi t h
  unfold tableGrid
  rw [← (ht a ha).on_cell () i hi t h]
  simp only [tableBit,unitBand,lowBand]
  by_cases hmem : t ∈ Set.Ico (1:ℝ) 2 <;> simp only [hmem,ite_true,ite_false,Nat.cast_one,Nat.cast_zero]

theorem label_sum {a : ℕ} (ha : a ∈ Ico 1 M) (h : D.z 0 = 1) (he : 2 ≤ D.z D.N)
    (ht : TableStep M D (tableBit unitBand)) (x : Profile ℕ) :
    mixed D (tableGrid D x a) (tableGrid D (tableBit unitBand) a)
    - mirror D (tableGrid D x (M-a)) (tableGrid D (tableBit unitBand) a)
    - mirror D (tableGrid D (tableBit unitBand) a) (tableGrid D x (M-a)) =
    total D (tableGrid D x a) directEdge +
    total D (tableGrid D x (M-a)) negativeFar +
    total D (tableGrid D x (M-a)) negativeFar := by
  have hw := band_samples ha ht
  rw [direct_band h he hw, mirror_swap' D (tableGrid D x (M-a)),sub_eq_add_neg,
    sub_eq_add_neg,neg_mirror_band h he hw]

end BandArch
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.BandArch
#print axioms pulse_samples
#print axioms pulse_range
#print axioms band_samples
#print axioms label_sum
