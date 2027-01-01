import ProgDiv

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

/-- The factors of every positive integer in the progression occur in this mesh. -/
theorem mesh_logs (M : ℕ) {D : Mesh} (h : D.z 0 = 1) {A : ℕ} (ha : (A:ℝ) < D.z D.N)
    (j B : ℕ) :
    meshSum M D (fun q => ∑ n ∈ segment M j B A, if q ∣ n then (1:ℝ) else 0) =
      logSegment M j B A := by
  calc
    _ = ∑ n ∈ segment M j B A,
        meshSum M D (fun q => if q ∣ n then (1:ℝ) else 0) := by
      unfold meshSum
      rw [sum_comm (s := segment M j B A)]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_comm (s := range D.M),mul_sum]
    _ = _ := by
      refine sum_congr rfl fun n hn => ?_
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_filter.mp hn).1
      exact mesh_divisors M h (Nat.zero_le B |>.trans_lt h₁) ((Nat.cast_le.mpr h₂).trans_lt ha)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms mesh_logs
