import ProgEnd
import PntWeak

/-!
The prime number theorem in the form used by the project, from the backported Mathlib proof, and the
end theorem of `ProgEnd` with that hypothesis discharged. Written by Claude, 24 December 2026.
-/

namespace Global366.PulsePNT

/-- The project's `PNT` is Mathlib's `Chebyshev.tendsto_psi_div_atTop`. -/
theorem pnt : PNT := Chebyshev.tendsto_psi_div_atTop

end Global366.PulsePNT

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
open Global366.PulsePNT Weighted93

/-- `from_identity` without the prime number theorem as a hypothesis. -/
theorem from_identity_pnt (hc : PositiveComparison) (ht : Large TwoValues)
    (hf : Large FixedIdentity) (scan : Predecessors200) :
    ¬ ∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  from_identity hc ht pnt hf scan

/-- The two limits of the reduction, with the prime number theorem discharged. -/
theorem prime_decomposition_pnt : PrimeLimits ↔ Large TwoValues ∧ Large FixedIdentity :=
  prime_decomposition.trans ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, pnt, h.2⟩⟩

end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression

open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms Chebyshev.tendsto_psi_div_atTop
#print axioms Global366.PulsePNT.pnt
#print axioms from_identity_pnt
#print axioms prime_decomposition_pnt
