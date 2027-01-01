import CorrBase
import BandMass

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {M : ℕ}

def trim (R : ℝ) (f : Profile ℕ) : Profile ℕ :=
  fun a v => if v < R then f a v else 0

theorem trim_pulse (d : Pulse M) (R : ℝ) : trim R (fullPulse d) = pulseTable d R := by
  funext a v
  by_cases h : v < R
  · rw [trim,ite_eq_left h,full_agrees d h a]
  · simp [trim,pulseTable,truncatedAt,Set.mem_Ico,h]

theorem trim_test (s : ℕ → ℝ → Prop) (hs : TableStep M grid (tableBit s))
    {R : ℝ} (hR : 192 ≤ R) (a : ℕ) (ha : a ∈ Ico 1 M) (v : ℝ) :
    trim R (tableBit s) a v = tableBit s a v := by
  by_cases hv : v < R
  · rw [trim,ite_eq_left hv]
  · have hl := hR.trans (le_of_not_gt hv)
    rw [trim,ite_eq_right hv]
    symm
    apply (hs a ha).off_grid () v (by linarith)
    intro h
    have he := h.2
    rw [show grid.z grid.N = 192 by norm_num [grid]] at he
    exact hl.not_gt he

theorem trim_test_step (s : ℕ → ℝ → Prop) (hs : TableStep M grid (tableBit s))
    {R : ℝ} (hR : 192 ≤ R) {D : Mesh} (hD : TableStep M D (tableBit s)) :
    TableStep M D (trim R (tableBit s)) := by
  intro a ha
  rw [show trim R (tableBit s) a = tableBit s a from funext (trim_test s hs hR a ha)]
  exact hD a ha

theorem trim_test_grid (s : ℕ → ℝ → Prop) (hs : TableStep M grid (tableBit s))
    {R : ℝ} (hR : 192 ≤ R) (D : Mesh) (a : ℕ) (ha : a ∈ Ico 1 M) :
    tableGrid D (trim R (tableBit s)) a = tableGrid D (tableBit s) a := by
  funext i
  simp only [tableGrid,trim_test s hs hR a ha]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms trim
#print axioms trim_pulse
#print axioms trim_test
#print axioms trim_test_step
#print axioms trim_test_grid
