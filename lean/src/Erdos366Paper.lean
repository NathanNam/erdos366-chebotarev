import EnergyAllowance
import EnergySimultaneous

/-! The five original theorem wrappers are unchanged.
The additional wrappers refer to the direct comparison in the revision. -/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace Erdos366Paper

/-- Hypothesis A of the paper: the stable comparison with tolerance `δ`. -/
abbrev HypothesisA (δ : ℝ) : Prop := Global366.ImaginaryStableSlack δ

/-- Hypothesis B of the paper: the finite search up to weight `2^200`. -/
abbrev HypothesisB : Prop := Weighted93.Predecessors200

/-- The block estimate of Section 5 of the paper. -/
abbrev BlockEstimate : Prop := Global366.GainLink.BlockEstimate

/-- No positive powerful `n` has a cube-full successor. -/
abbrev NoSolution : Prop := ¬∃ n : ℕ, 0<n ∧ Nat.Full 2 n ∧ Nat.Full 3 (n+1)

/-- Theorem 1.1. Hypotheses A (tolerance 0.051) and B exclude every solution. -/
theorem theorem_1_1 (hA : HypothesisA 0.051) (hB : HypothesisB) : NoSolution :=
  Global366.finish_imaginary_slack hA hB

/-- Theorem 1.1 for any tolerance up to 0.051. -/
theorem theorem_1_1_of_le {δ : ℝ} (hA : HypothesisA δ) (hδ : δ ≤ 0.051)
    (hB : HypothesisB) : NoSolution :=
  Global366.finish_direct (Global366.box_of_imaginary_slack hA hδ) hB

/-- Theorem 1.2. Every solution satisfies `n+1 < 2^456`. No hypothesis. -/
theorem theorem_1_2 {n : ℕ} (hn : 0 < n) (h2 : Nat.Full 2 n) (h3 : Nat.Full 3 (n+1)) :
    n+1 < 2^456 :=
  Consecutive366.original_bound hn h2 h3

/-- Theorem 1.3, first part. The block estimate implies Hypothesis A. -/
theorem theorem_1_3 (hb : BlockEstimate) : HypothesisA 0.051 :=
  Global366.GainLink.comparison hb

/-- Theorem 1.3, second part. The block estimate and Hypothesis B exclude every solution. -/
theorem theorem_1_3_solution (hb : BlockEstimate) (hB : HypothesisB) : NoSolution :=
  Global366.GainLink.erdos366 hb hB

/-- Theorem 1.1 with the direct proof and the larger tolerance. -/
theorem direct_main {δ : ℝ} (hA : HypothesisA δ) (hd : δ ≤ 0.0514157)
    (hB : HypothesisB) : NoSolution :=
  Global366.SlotEnergy.direct_of_le hA hd hB

/-- Theorem 1.3 with the enlarged error budget. -/
theorem direct_block (hb : Global366.SlotEnergy.BlockAt 0.0275807) (hB : HypothesisB) :
    NoSolution :=
  Global366.SlotEnergy.relaxed_block hb hB

end Erdos366Paper
#print axioms Erdos366Paper.direct_main
#print axioms Erdos366Paper.direct_block

#print Global366.ImaginaryStableSlack
#print Weighted93.Predecessors200
#print axioms Erdos366Paper.theorem_1_1
#print axioms Erdos366Paper.theorem_1_1_of_le
#print axioms Erdos366Paper.theorem_1_2
#print axioms Erdos366Paper.theorem_1_3
#print axioms Erdos366Paper.theorem_1_3_solution
