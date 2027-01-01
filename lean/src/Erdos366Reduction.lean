import PivotChainEnd
import UnfoldEnd
import Erdos366Paper

/-! Wrappers for the second conditional deduction in the paper: the weighted
comparison by lengths, the two null-pair limits and the finite search exclude
every solution. The packet construction between them is a theorem. The last
block gives the label form of Hypothesis C, which involves no number field, and
the positive-mass form of the comparison. Nothing here proves any hypothesis. -/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace Erdos366Paper
open Global366.SlotEnergy.Component.Splice.Cross.Tail

/-- Hypothesis C of the paper for the cube-full candidate `a`: at every large
auxiliary prime, the energy pairing of a truncated carry with a second carry,
and with a fixed compact binary test, tends to zero as the cutoff grows. -/
abbrev HypothesisC (a : ℕ) : Prop := AnalyticAt (-(a:ℤ))

/-- The same limits stated for tests depending only on the cyclotomic label,
with the explicit reflected pairing. -/
abbrev HypothesisC' (a : ℕ) : Prop := Sink.SideAt (-(a:ℤ))

/-- Hypothesis D of the paper: the weighted comparison by lengths for every
regular presentation. -/
abbrev HypothesisD : Prop := Global366.SlotEnergy.LengthComparison

/-- The two forms of Hypothesis C are equivalent. -/
theorem hypothesisC_iff (a : ℕ) : HypothesisC' a ↔ HypothesisC a :=
  Sink.side_iff _

/-- The packet construction needs no hypothesis. -/
theorem packet_construction (A : ℤ) : Sink.Exchange.BlockAt A :=
  Sink.Exchange.Census.Pivot.block_at A

/-- Theorem 6.3. Under Hypothesis C the construction yields, for each of the 24
marks, regular presentations whose four costs obey the stated bounds, with the
constants chosen in the stated order. -/
theorem theorem_6_3 (a : ℕ) (hC : HypothesisC a) :
    Global366.SlotEnergy.Component.Estimates (-(a:ℤ)) :=
  Global366.SlotEnergy.Component.estimates_of_inputs
    (inputs_of_cutoffs
      (cutoff_of_carries
        (Sink.assemble ((Sink.side_iff _).mpr hC)
          (Sink.Exchange.Census.Pivot.geometry_at _)) hC))

/-- Theorem 1.4. Hypotheses C (on the stated range), D and B exclude every solution. -/
theorem theorem_1_4 (hD : HypothesisD)
    (hC : ∀ a : ℕ, 2^60 < a → a < 2^456 → HypothesisC a) (hB : HypothesisB) :
    NoSolution :=
  Sink.Exchange.Census.Pivot.from_null_pairs hD hC hB

/-- Theorem 1.4 with Hypothesis C on label-dependent tests. -/
theorem theorem_1_4_sides (hD : HypothesisD)
    (hC : ∀ a : ℕ, 2^60 < a → a < 2^456 → HypothesisC' a) (hB : HypothesisB) :
    NoSolution :=
  Sink.Exchange.Census.Pivot.from_sides hD hC hB

/-- The statement of Proposition 6.5 (2): the two limits for label tables, at
every sufficiently large prime, with no number field. -/
abbrev HypothesisCLabels : Prop := Reflection.PrimeLimits

/-- Proposition 6.5 (2). Hypothesis C for `a`, on label-dependent tests, is
equivalent to the label form. -/
theorem proposition_6_5 (a : ℕ) : HypothesisC' a ↔ HypothesisCLabels :=
  Reflection.side_prime _

/-- Proposition 6.5 (2) for Hypothesis C as stated in the paper. -/
theorem proposition_6_5_null (a : ℕ) : HypothesisC a ↔ HypothesisCLabels :=
  (hypothesisC_iff a).symm.trans (proposition_6_5 a)

/-- Proposition 6.5 (3). Hypothesis C does not depend on the integer. -/
theorem hypothesisC_independent (a b : ℕ) : HypothesisC a ↔ HypothesisC b :=
  (proposition_6_5_null a).trans (proposition_6_5_null b).symm

/-- Proposition 6.5 (3). Theorem 1.4 with the label form of Hypothesis C. -/
theorem theorem_1_4_labels (hD : HypothesisD) (hC : HypothesisCLabels)
    (hB : HypothesisB) : NoSolution :=
  Reflection.from_prime_limits hD hC hB

/-- The comparison imposed for one prescribed family of local rows, with the
frame condition and the fee restricted to packets of positive mass. -/
abbrev HypothesisDPositive : Prop := Global366.SlotEnergy.PositiveComparison

/-- The positive-mass form implies Hypothesis D. -/
theorem hypothesisD_of_positive (h : HypothesisDPositive) : HypothesisD :=
  Global366.SlotEnergy.length_of_positive h

end Erdos366Paper

#print Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.PrimeLimits
#print Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.TablePairs
#print Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.tablePair
#print axioms Erdos366Paper.proposition_6_5
#print axioms Erdos366Paper.proposition_6_5_null
#print axioms Erdos366Paper.hypothesisC_independent
#print axioms Erdos366Paper.theorem_1_4_labels
#print axioms Erdos366Paper.hypothesisD_of_positive
#print Global366.SlotEnergy.LengthComparison
#print Global366.SlotEnergy.Component.Splice.Cross.Tail.AnalyticAt
#print Global366.SlotEnergy.Component.Splice.Cross.Tail.NullPairs
#print axioms Erdos366Paper.hypothesisC_iff
#print axioms Erdos366Paper.packet_construction
#print Global366.SlotEnergy.Component.RowBounds
#print axioms Erdos366Paper.theorem_6_3
#print axioms Erdos366Paper.theorem_1_4
#print axioms Erdos366Paper.theorem_1_4_sides
