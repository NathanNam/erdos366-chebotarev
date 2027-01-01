import Erdos366Reduction
import AbelRange

/-! Wrappers for the paper after the two null-pair limits became theorems.
The limits hold for every integer, so the second conditional deduction keeps two
hypotheses: the weighted comparison by lengths and the finite search. The last
block gives the smaller search domain. Nothing here proves the comparison or
the search. -/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace Erdos366Paper
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression

/-- The two limits in the label form hold, starting at the prime 3. -/
theorem hypothesisCLabels_holds : HypothesisCLabels := prime_limits

/-- The two limits hold for every integer `a`, as stated in the paper. -/
theorem hypothesisC_holds (a : ℕ) : HypothesisC a :=
  (proposition_6_5_null a).mpr hypothesisCLabels_holds

/-- The same on label-dependent tests, for every integer. -/
theorem hypothesisC'_holds (A : ℤ) : Sink.SideAt A := side_all A

/-- The cost bounds of the construction, with no hypothesis. -/
theorem theorem_6_3_proved (a : ℕ) :
    Global366.SlotEnergy.Component.Estimates (-(a:ℤ)) :=
  theorem_6_3 a (hypothesisC_holds a)

/-- For every tolerance, one field carries presentations for all 24 marks whose
total cost is below the tolerance at every large even degree. -/
theorem small_costs (A : ℤ) {ε : ℝ} (h : 0 < ε) :
    Global366.SlotEnergy.Component.SmallTogether A ε :=
  Global366.SlotEnergy.Component.small_together A h

/-- The second deduction with two hypotheses: the comparison and the search. -/
theorem theorem_1_4_proved (hD : HypothesisD) (hB : HypothesisB) : NoSolution :=
  theorem_1_4_labels hD hypothesisCLabels_holds hB

/-- The same from the positive-mass form of the comparison. -/
theorem theorem_1_4_positive (hD : HypothesisDPositive) (hB : HypothesisB) : NoSolution :=
  theorem_1_4_proved (hypothesisD_of_positive hD) hB

/-- The smaller finite search: weights up to `7 * 2^192 / 6`. -/
abbrev HypothesisBShort : Prop := Global366.SlotEnergy.Component.ShortScan

/-- The smaller search is part of the original one. -/
theorem short_of_B (hB : HypothesisB) : HypothesisBShort :=
  Global366.SlotEnergy.Component.short_of_full hB

/-- The second deduction with the comparison and the smaller search. -/
theorem theorem_1_4_short (hD : HypothesisD) (hB : HypothesisBShort) : NoSolution :=
  Global366.SlotEnergy.Component.from_short_scan hD hB

end Erdos366Paper

#print Global366.SlotEnergy.Component.ShortScan
#print Global366.SlotEnergy.Component.SmallTogether
#print Global366.SlotEnergy.Component.AtCost
#print axioms Erdos366Paper.hypothesisCLabels_holds
#print axioms Erdos366Paper.hypothesisC_holds
#print axioms Erdos366Paper.hypothesisC'_holds
#print axioms Erdos366Paper.theorem_6_3_proved
#print axioms Erdos366Paper.small_costs
#print axioms Erdos366Paper.theorem_1_4_proved
#print axioms Erdos366Paper.theorem_1_4_positive
#print axioms Erdos366Paper.short_of_B
#print axioms Erdos366Paper.theorem_1_4_short
