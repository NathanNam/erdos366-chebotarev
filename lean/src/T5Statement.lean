import T5Family
import T5Ordinary

namespace Erdos366.Prices.Tap
open Erdos366.Prices.Body Erdos366.Prices.Cone Erdos366.Prices.Mixing
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {K X D : Type} [Field K] {v : AbsoluteValue K ℝ}

/-- Prices, Proposition 3.5 (ordinary tap bound), lines 1878–1885.
The old and new prices are real, and the new tensor is given by the
sum over the original assignments with a basis leg at every new site. -/
theorem proposition_3_5 {I : Type} [Fintype I] [Fintype D] [Nonempty D]
    (hv : IsNonarchimedean v) (P : Functional circleWidth v)
    {Z : Format} {S : I → Z.Index → K} (hS : ∀ i, Z.cut.Decay v (S i))
    (hn : total S ≠ 0) (f : I → D) {A : Finset Plane} (ha : A.Nonempty)
    (ht : HasCopies Z.cut S f A) (B : Finset Plane) :
    ∃ r s : ℝ, ↑r = ordinary P Z.cut (total S) ∧
      ↑s = ordinary P (Z.cut.prod (finiteCut (sites B D))) (withTaps S f B) ∧
      0 ≤ s-r ∧ s-r ≤ (circleWidth (A ∪ B) - circleWidth A) * Real.log (Fintype.card D) := by
  obtain ⟨g,hr,he⟩ := read_total ha ht
  rw [he B]
  exact increment hv P Z.mass (Cuts.Decay.sums hv hS) hn g ha hr B

/-- If the requested records leave width unchanged,
their entire family can be added at zero cost, including infinite legs. -/
theorem no_extra_cost {I : Type} [Fintype I] [Fintype D] [Nonempty D]
    (hv : IsNonarchimedean v) (P : Functional circleWidth v)
    {Z : Format} {S : I → Z.Index → K} (hS : ∀ i, Z.cut.Decay v (S i))
    (hn : total S ≠ 0) (f : I → D) {A : Finset Plane} (ha : A.Nonempty)
    (ht : HasCopies Z.cut S f A) (B : Finset Plane)
    (he : circleWidth (A ∪ B) = circleWidth A) :
    ordinary P (Z.cut.prod (finiteCut (sites B D))) (withTaps S f B) =
      ordinary P Z.cut (total S) := by
  obtain ⟨r,s,hr,hs,hl,hu⟩ := proposition_3_5 hv P hS hn f ha ht B
  rw [he, sub_self, zero_mul] at hu
  rw [← hr, ← hs, show s = r by linarith]

end
end Erdos366.Prices.Tap
