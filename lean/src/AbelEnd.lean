import AbelLimits

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open Weighted93 Sink Sink.Exchange Sink.Exchange.Census.Pivot

/-- Both vanishing assertions hold starting at the first odd prime. -/
theorem prime_limits : PrimeLimits := by
  refine ⟨3,?_⟩
  intro M h hm
  let : NeZero M := ⟨hm.ne_zero⟩
  exact table_pairs hm (by omega)

theorem side_all (A : ℤ) : SideAt A := (side_prime A).mpr prime_limits

theorem limits_proved : limitsInput := uniform_iff.mpr prime_limits

/-- The global comparison and the finite computation remain as inputs. -/
theorem from_comparison (hc : PositiveComparison) (scan : Predecessors200) :
    ¬ ∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  from_positive hc prime_limits scan

theorem from_length (hc : LengthComparison) (scan : Predecessors200) :
    ¬ ∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  statement hc limits_proved scan

#check product_all
#check fixed_identity
#check reverse_identity
#check large_fixed_identity
#check table_pairs
#check prime_limits
#check limits_proved
#check from_comparison
#check from_length

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms prime_limits
#print axioms side_all
#print axioms limits_proved
#print axioms from_comparison
#print axioms from_length
