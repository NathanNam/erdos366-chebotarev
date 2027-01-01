import AH21Sum
import AH21Slots

namespace Erdos366.GraphLift
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open scoped Classical
open Erdos366.Flag
open Erdos366.BlockFlag Erdos366.Layer
variable {p : Nat.Primes} {E ι : Type} [Field E] {m k r : ℕ} (π : Layout m k r)
  (τ : ι → Layer.Slot p E) (q : ι → ℕ) (x : ι → Fin m → E) (b c : ι → Fin k → E)

variable [Fintype ι] (z : ι → Fin m → E)

theorem graph_filtered (h : filtered τ q b c) (a : synchronized τ x b c z) :
    filtered τ q (together π x b) (together π z c) :=
  (synchronized_levels π τ q x b c z h a).1

theorem graph_correction (h : filtered τ q b c) (a : synchronized τ x b c z) :
    correction τ q (together π x b) (together π z c) = correction τ q b c := by
  unfold correction
  exact Finset.sum_congr rfl fun t _ =>
    congrArg (increment t) (synchronized_factor π τ q x b c z h a t)

variable [NumberField E] [IsGalois ℚ E]

/-- Apply the same change to the two coordinate groups. Use the original
outer determinants at every slot, for all real shifts at once. -/
theorem joint_change (h : filtered τ q b c) (a : synchronized τ x b c z)
    (F : Coordinates p E r) (d : Fin r → ℝ) :
    signedCost τ q F (together π x b) d =
      signedCost τ q F (together π z c) d - correction τ q b c := by
  rw [all_slots τ q _ _ F d (graph_filtered π τ q x b c z h a),
    graph_correction π τ q x b c z h a,add_sub_cancel_right]

end
end Erdos366.GraphLift
