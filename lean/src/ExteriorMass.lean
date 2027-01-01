import SinkBuffer
import SinkMixed
import SinkLabels
import SinkCommon
import BreakArchKernel

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
open GainLink.Packet GainLink NumberField Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {K : Type} [Field K] [NumberField K] {M : ℕ} {D : Mesh}
  {l m k cap : ℕ} {X : ℝ}

def width (D : Mesh) (l : ℕ) := cellRight D.z l - cellLeft D.z l

def far (M : ℕ) (D : Mesh) (l : ℕ) : ℝ :=
  if (M:ℝ)-1 ≤ D.z l then width D l else 0

theorem width_nn (hl : l < D.N) : 0 ≤ width D l :=
  sub_nonneg.mpr (Ends.reciprocals hl).2.le

theorem far_nn (M : ℕ) (hl : l < D.N) : 0 ≤ far M D l := by
  unfold far
  split
  · exact width_nn hl
  · exact le_rfl

theorem step (hl : l < D.N) : D.z l < D.z (l+1) :=
  D.increasing hl.le hl (Nat.lt_succ_self _)

theorem positive (hl : l ≤ D.N) : 0 < D.z l :=
  D.positive.trans_le (D.increasing.monotoneOn (Nat.zero_le _) hl (Nat.zero_le _))

theorem widths (h : D.z 0 = 1) :
    ∑ l ∈ range D.N, width D l ≤ 1 := by
  unfold width cellLeft cellRight
  rw [sum_range_sub',h,div_one]
  exact sub_le_self _ (one_div_pos.mpr (positive le_rfl)).le

theorem fars (hM : 385 ≤ (M:ℝ)) :
    ∑ l ∈ range D.N, far M D l ≤ 1/((M:ℝ)-1) := by
  have bnd (n : ℕ) (hn : n ≤ D.N) :
      (∑ l ∈ range n, far M D l) ≤ 1/((M:ℝ)-1) - min (1/((M:ℝ)-1)) (1/D.z n) := by
    induction n with
    | zero => rw [sum_range_zero]; exact sub_nonneg.mpr (min_le_left _ _)
    | succ n ih =>
      have hs : n < D.N := hn
      specialize ih hs.le
      rw [sum_range_succ,far]
      split
      · next he =>
        have hh := one_div_le_one_div_of_le (by linarith : (0:ℝ) < M-1) he
        rw [min_eq_right hh] at ih
        rw [min_eq_right ((Ends.reciprocals hs).2.le.trans hh),width,cellRight,cellLeft]
        linarith
      · rw [add_zero]
        exact ih.trans (sub_le_sub_left (min_le_min_left _ (Ends.reciprocals hs).2.le) _)
  exact (bnd D.N le_rfl).trans (sub_le_self _ (le_min (one_div_pos.mpr (by linarith)).le
    (one_div_pos.mpr (positive le_rfl)).le))

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
#print axioms widths
#print axioms fars
