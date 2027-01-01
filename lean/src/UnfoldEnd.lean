import UnfoldUniform
import UnfoldSourceFrame
import UnfoldSourceBranch

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open NumberField GainLink.Packet GainLink Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {M : ℕ}

namespace Reflection
variable (T : Slots K M) {D : Mesh} {x y : Prof K}

open Sink Sink.Exchange.Census.Pivot Weighted93

theorem one_cover (A : ℤ) : limitsInput ↔ SideAt A :=
  uniform_iff.trans (side_prime A).symm

/-- The analytic limit hypothesis no longer quantifies over any number field. -/
theorem from_prime_limits (hc : LengthComparison) (ha : PrimeLimits)
    (scan : Predecessors200) :
    ¬∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  statement hc (uniform_iff.mpr ha) scan

/-- The specialized weighted frame inequality, finite label limits, and scan suffice. -/
theorem from_positive (hc : PositiveComparison) (ha : PrimeLimits)
    (scan : Predecessors200) :
    ¬∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  from_prime_limits (length_of_positive hc) ha scan

theorem from_one_cover (hc : LengthComparison) (ha : SideAt 0) (scan : Predecessors200) :
    ¬∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  statement hc ((one_cover 0).mpr ha) scan

#check from_prime_limits
#check from_positive
#check from_one_cover

end Reflection
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Reflection.one_cover
#print axioms Reflection.from_prime_limits
#print axioms Reflection.from_positive
#print axioms Reflection.from_one_cover
