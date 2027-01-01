import BandArchSquare

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
open GainLink.Packet Finset Filter MeasureTheory Spectral93
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4100000

namespace BandArch
variable {D E : Mesh} {i j M : ℕ}

def lowBand (v : ℝ) : ℝ := if v ∈ Set.Ico 1 2 then 1 else 0

theorem cut_cell {w : ℕ → ℝ} (h : D.z 0 = 1) (hw : samplesOn D w lowBand)
    (φ : ℝ → ℝ) (hi : i < D.N) :
    w i * (φ (D.z (i+1)) - φ (D.z i)) =
      φ (min (D.z (i+1)) 2) - φ (min (D.z i) 2) := by
  have hm := zlt D hi
  have hlo : 1 ≤ D.z i := h.symm.le.trans (zle D hi.le)
  have hs := hw i hi (D.z i) ⟨le_rfl,hm⟩
  by_cases hh : D.z i < 2
  · rw [show w i = 1 from hs.trans (ite_eq_left (show D.z i ∈ Set.Ico (1:ℝ) 2 from ⟨hlo,hh⟩))]
    have hb : D.z (i+1) ≤ 2 := by
      by_contra! hb
      have hn := hw i hi 2 ⟨hh.le,hb⟩
      simp [lowBand] at hn
      simp [lowBand,hlo,hh,hn] at hs
    rw [min_eq_left hh.le,min_eq_left hb,one_mul]
  · have hn : w i = 0 := by simpa [lowBand,hh] using hs
    rw [hn,min_eq_right (le_of_not_gt hh),min_eq_right ((le_of_not_gt hh).trans hm.le),zero_mul, sub_self]

theorem total_band {w : ℕ → ℝ} (h : D.z 0 = 1) (he : 2 ≤ D.z D.N)
    (hw : samplesOn D w lowBand) (φ : ℝ → ℝ) :
    total D w φ = φ 2 - φ 1 := by
  unfold total
  rw [sum_congr rfl (fun i hi => cut_cell h hw φ (mem_range.mp hi)),
      sum_range_sub (fun i => φ (min (D.z i) 2)), min_eq_right he,h,min_eq_left (by norm_num : (1:ℝ) ≤ 2)]

def edge (P : ℝ → ℝ → ℝ) (u : ℝ) := P (1/u) (1/2) - P (1/u) 1

theorem grid_band {w : ℕ → ℝ} (h : D.z 0 = 1) (he : 2 ≤ D.z D.N)
    (hw : samplesOn D w lowBand) (P : ℝ → ℝ → ℝ) (c : ℕ → ℝ) :
    gridSum P D c w = total D c (edge P) := by
  refine sum_congr rfl fun i _ => ?_
  let φ := fun u => P (cellLeft D.z i) (1/u) - P (cellRight D.z i) (1/u)
  have ho : (∑ j ∈ range D.N, c i*w j*row P D i j) = c i * total D w φ := by
    rw [total,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [φ, row, rect, cellLeft, cellRight]
    ring
  rw [ho, total_band h he hw]
  simp only [φ, edge, cellLeft, cellRight, div_one]
  ring

def diagonalEdge (u : ℝ) := -G (1/min u 2)
def directEdge (u : ℝ) := diagonalEdge u + edge nearP u
def negativeFar (u : ℝ) := -edge farP u

theorem direct_band {w : ℕ → ℝ} (h : D.z 0 = 1) (he : 2 ≤ D.z D.N)
    (hw : samplesOn D w lowBand) (c : ℕ → ℝ) :
    mixed D c w = total D c directEdge := by
  rw [mixed_sum,grid_band h he hw]
  unfold total
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have eq := cut_cell h hw (fun u => -G (1/u)) (mem_range.mp hi)
  simp only [directEdge,diagonalEdge,cellLeft,cellRight]
  linear_combination c i * eq

theorem neg_mirror_band {w : ℕ → ℝ} (h : D.z 0 = 1) (he : 2 ≤ D.z D.N)
    (hw : samplesOn D w lowBand) (c : ℕ → ℝ) :
    -mirror D c w = total D c negativeFar := by
  rw [mirror_sum,grid_band h he hw]
  simp only [total, negativeFar, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

end BandArch
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.BandArch
#print axioms total_band
#print axioms direct_band
#print axioms neg_mirror_band
