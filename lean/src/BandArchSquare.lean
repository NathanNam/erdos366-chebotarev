import BandArchKernels

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
open GainLink.Packet Finset Filter MeasureTheory Spectral93
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4100000

namespace BandArch
variable {D E : Mesh} {i j M : ℕ}

def gridSum (P : ℝ → ℝ → ℝ) (D : Mesh) (c d : ℕ → ℝ) :=
  ∑ i ∈ range D.N, ∑ j ∈ range D.N, c i * d j * row P D i j

theorem split_square (h : ℕ → ℕ → ℝ) (N : ℕ) :
    (∑ m ∈ range N, ∑ l ∈ range N, h m l) =
    (∑ m ∈ range N, h m m) + ∑ l ∈ range N, ∑ m ∈ range l, (h l m + h m l) := by
  induction N with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ, sum_add_distrib]
    simp only [sum_add_distrib] at ih
    rw [ih]
    ring

theorem mixed_sum (D : Mesh) (c d : ℕ → ℝ) :
    mixed D c d =
      (∑ i ∈ range D.N, c i*d i*(G (cellRight D.z i) - G (cellLeft D.z i))) +
      gridSum nearP D c d := by
  have hd : (∑ i ∈ range D.N, (gridDiag D.z (c+d) i - gridDiag D.z c i - gridDiag D.z d i)) =
      ∑ i ∈ range D.N, (c i*d i*(G (cellRight D.z i) - G (cellLeft D.z i)) + c i*d i*row nearP D i i) :=
    sum_congr rfl fun _ hi => diag_row c d (mem_range.mp hi)
  have hc : (∑ i ∈ range D.N, ∑ j ∈ range i, (gridCross D.z (c+d) i j -
      gridCross D.z c i j - gridCross D.z d i j)) =
      ∑ i ∈ range D.N, ∑ j ∈ range i, (c i*d j*row nearP D i j + c j*d i*row nearP D j i) :=
    sum_congr rfl fun _ hi => sum_congr rfl fun _ hj => cross_row c d (mem_range.mp hi) (mem_range.mp hj)
  unfold mixed direct gridSum
  rw [split_square]
  simp only [sum_sub_distrib,sum_add_distrib] at hd hc ⊢
  linarith only [hd,hc]

theorem mirror_sum (D : Mesh) (c d : ℕ → ℝ) :
    mirror D c d = gridSum farP D c d :=
  sum_congr rfl fun _ hi => sum_congr rfl fun _ hj =>
    mirror_row c d (mem_range.mp hi) (mem_range.mp hj)

theorem mirror_swap' (D : Mesh) (c d : ℕ → ℝ) : mirror D d c = mirror D c d := by
  rw [mirror_sum,mirror_sum]
  unfold gridSum
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [row_sym far_sym D j i,mul_comm (d j)]

end BandArch
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.BandArch
#print axioms mixed_sum
#print axioms mirror_sum
#print axioms mirror_swap'
