import P13Comparison

namespace Erdos366.Prices.Laws
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {A K I X Y : Type} [Field K] [NumberField K] [Field A]
variable {H : ColdPrice A} {i : K →+* A} {t : ℝ} {s : Finset (FinPlace K)}
variable [CharZero A] {F : Type} [Field F] [NumberField F] {j : F →+* A}
variable {v : FinPlace ℚ}

/-- Prices, Theorem 1.3 (lines 215–239). A single choice of all the
prime laws precedes every number field, embedding, tensor and scale.
Finite places of ℚ index primes via primeIndex. -/
theorem theorem_1_3 :
    ∃ (G : Functional circleWidth (trivAV (AlgebraicClosure ℚ)))
      (ρ : PairLaws (AlgebraicClosure ℚ)),
      Geometric G ∧ Marginals ρ ∧ ImageLaws ρ ∧
      ScaleRule (AlgebraicClosure ℚ) ∧ Dominates G ρ ∧ Budget G ρ :=
  comparison _

/-- The place events really partition the entire ambient pair space. -/
theorem unique_restriction (q : LocalPair A v 1) (i : K →+* A) :
    ∃! w : PPlace K v.resPrime.val, q ∈ restricted i v w := by
  let a := q.place.comp i.injective
  have hu : IsNonarchimedean a := by
    intro x y
    change q.place (i (x + y)) ≤ _
    rw [map_add]
    exact q.ultra _ _
  have hp : a v.resPrime.val = (v.resPrime.val : ℝ)⁻¹ := by
    change q.place (i _) = _
    rw [map_natCast,normalized]
  obtain ⟨w,hw⟩ := PPlace.exists_abv_eq hu v.resPrime.property hp
  refine ⟨w,?_,?_⟩
  · intro y
    rw [hw]
    rfl
  · intro z hz
    apply PPlace.abv_injective
    change z.val.abv = w.val.abv
    rw [hw]
    exact AbsoluteValue.ext fun y => (hz y).symm

/-- The very same summable series indexed literally by the rational primes. -/
theorem prime_budget [Algebra.IsAlgebraic ℚ A] {G : Functional circleWidth (trivAV A)}
    {ρ : PairLaws A} (h : Budget G ρ) (T : Test A) (ht : 0 < t) :
    Summable (fun p : Nat.Primes => expected G ρ T ht (primeIndex.symm p)) ∧
    (∑' p : Nat.Primes, expected G ρ T ht (primeIndex.symm p)) ≤ t * hInfinity T := by
  obtain ⟨_,hs,hb⟩ := h T t ht
  exact ⟨primeIndex.symm.summable_iff.mpr hs,
    (primeIndex.symm.tsum_eq (expected G ρ T ht)).trans_le hb⟩

end
end Erdos366.Prices.Laws
