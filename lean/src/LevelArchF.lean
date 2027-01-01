import LevelStage

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Arch
open GainLink.Packet GainLink NumberField Finset Interlace
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000

abbrev Form := ℕ → ℕ → ℝ
def kernel (d r : Form) :=
  (∑ m ∈ range grid.N, d m m * gridDiag grid.z (fun _ => 1) m) +
  (∑ l ∈ range grid.N, ∑ m ∈ range l, d l m * gridCross grid.z (fun _ => 1) l m) -
  (∑ l ∈ range grid.N, ∑ m ∈ range grid.N, r l m *
    gridReflect grid.z (fun _ => 1) (fun _ => 1) l m)

def outer (x y : ℕ → ℝ) : Form := fun l m => x l * y m

theorem ordinary (x y : ℕ → ℝ) :
    kernel (outer x x) (outer x y) = labelGrid grid.N grid.z x y := by
  unfold kernel outer labelGrid
  refine congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine sum_congr rfl fun _ _ => ?_
    unfold gridDiag diagonalSource
    ring
  · refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    unfold gridCross crossSource
    ring
  · refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    unfold gridReflect reflectionSource
    ring

theorem add (d r d' r' : Form) : kernel (d+d') (r+r') = kernel d r + kernel d' r' := by
  simp only [kernel,Pi.add_apply,add_mul,sum_add_distrib]
  ring

theorem sub (d r d' r' : Form) : kernel (d-d') (r-r') = kernel d r - kernel d' r' := by
  simp only [kernel,Pi.sub_apply,sub_mul,sum_sub_distrib]
  ring

theorem scale (c : ℝ) (d r : Form) : kernel (c • d) (c • r) = c * kernel d r := by
  simp only [kernel,Pi.smul_apply,smul_eq_mul,mul_sub,mul_add,mul_sum,mul_assoc]

theorem kernel_sum {I : Type} [Fintype I] (d r : I → Form) :
    kernel (∑ i, d i) (∑ i, r i) = ∑ i, kernel (d i) (r i) := by
  suffices ∀ s : Finset I, kernel (∑ i ∈ s, d i) (∑ i ∈ s, r i) =
      ∑ i ∈ s, kernel (d i) (r i) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [kernel]
  | @insert a s h ih =>
    rw [sum_insert h,sum_insert h,sum_insert h,add,ih]

theorem pure (x : ℕ → ℝ) :
    kernel 0 (outer x x) = -Reflection.mirror grid x x := by
  simp only [kernel,outer,Pi.zero_apply,zero_mul,sum_const_zero,add_zero,zero_sub]
  apply congrArg Neg.neg
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  unfold gridReflect reflectionSource
  ring

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Arch
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Arch
#print axioms ordinary
#print axioms add
#print axioms sub
#print axioms scale
#print axioms kernel_sum
#print axioms pure
