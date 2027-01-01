import UnfoldClip
import UnfoldLabel
import UnfoldInt

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open NumberField GainLink.Packet GainLink Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {M : ℕ}

namespace Reflection
variable (T : Slots K M) {D : Mesh} {x y : Prof K}

def slice (D : Mesh) (x y : Prof K) (p : Nat.Primes) (δ : ℝ) (r : ℕ) :=
  (1/(p.val:ℝ)^r) * ∫ w in Set.Ico (D.z 0) (D.z D.N/(p.val:ℝ)^r),
    kernel M p δ (samples T x) (samples T y) r w / w^2

def seriesPart (D : Mesh) (x y : Prof K) (p : Nat.Primes) (δ : ℝ) :=
  Real.log p.val * ((Module.finrank ℚ K:ℝ) *
    ∑ r ∈ range (D.M+1), slice T D x y p δ r)

omit [IsGalois ℚ K] in
theorem last_zero (D : Mesh) (x y : Prof K) (p : Nat.Primes) (δ : ℝ) :
    slice T D x y p δ D.M = 0 := by
  have ha : D.z D.N / (p.val:ℝ)^D.M ≤ D.z 0 := by
    simpa using mesh_covers D p (r:=D.M) le_rfl
  simp [slice,Set.Ico_eq_empty_of_le ha]

theorem prime_unfold (hs : LabelProfile T x) (ht : LabelProfile T y)
    (hx : D.Step x) (hy : D.Step y) (p : Nat.Primes) :
    primeMix T D x y p = seriesPart T D x y p (discShare K p) := by
  have h := band_kernel T p D.M x y (samples T x) (samples T y)
    (fun g t => (T.sample_at hs g t).symm) (fun g t => (T.sample_at ht g t).symm)
  unfold primeMix seriesPart
  simp_rw [h, mul_div_assoc]
  rw [integral_const_mul,int_unfold p D.M _ D.positive _
    (kernel_integrable T p (discShare K p) hx hy),sum_range_succ,last_zero,add_zero]
  refine congrArg (Real.log p.val * ·) (congrArg ((Module.finrank ℚ K:ℝ) * ·)
    (sum_congr rfl fun r hr => ?_))
  unfold slice
  rw [kernel_clip T p _ hx hy r (mem_range.mp hr).le]

end Reflection
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Reflection.last_zero
#print axioms Reflection.prime_unfold
