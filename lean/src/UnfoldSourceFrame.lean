import UnfoldSourceEnd
import CrossMetric

/-! Positive-mass form of the weighted corollary specialized to one
symmetric block. The theorem below proves an implication only. -/
namespace Global366.SlotEnergy
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open MeasureTheory Finset Polynomial
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : Nat.Primes}
variable {P S L : Type} [Fintype P] [Fintype S] [Fintype L]
  {n : ℕ} {x y c d : K} {T : Family K}

namespace Presentation
variable (D : Presentation x y P S L n)
    (Y : System K (Module.finrank ℚ K) n) (T : Family K)
    (t : (K →ₐ[ℚ] ℂ) → P → ℝ)

def positiveMass := univ.filter (fun i => 0 < R (counts D.marked i))

def positiveBound : Prop :=
  (∀ τ, ∀ i ∈ D.positiveMass, 0 < t τ i) ∧
  (∀ τ τ' : K →ₐ[ℚ] ℂ, (∀ a, τ' a = star (τ a)) → ∀ i ∈ D.positiveMass, t τ' i = t τ i) ∧
  ∀ τ w, (∑ i ∈ D.positiveMass, (t τ i)^2 * ‖evalRow D.rows τ w i‖^2) ≤ dualSquare w

def positiveFee :=
  -∑ i ∈ D.positiveMass, R (counts D.marked i) * ((∑ τ, Real.log (t τ i)) / (Module.finrank ℚ K:ℝ))

omit [IsGalois ℚ K] in
theorem positive_bound (ht : WeightedBound D.rows t) : D.positiveBound t := by
  refine ⟨fun τ i _ => ht.1 τ i, fun τ τ' h i _ => ht.2.1 τ τ' h i, fun τ w => ?_⟩
  exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))) (ht.2.2 τ w)

omit [IsGalois ℚ K] in
theorem positive_fee : D.positiveFee t = frameFee (counts D.marked) t := by
  unfold positiveFee frameFee
  congr 1
  refine sum_subset (subset_univ _) ?_
  intro i hi ho
  have hz := le_of_not_gt (fun h => ho (mem_filter.mpr ⟨hi,h⟩))
  rw [le_antisymm hz (Component.Splice.Cross.nonneg_R _),zero_mul]

def PositiveStatement : Prop :=
  let e : ℝ := Module.finrank ℚ K
  let Δ := (n:ℝ) * Fixed.intervalR
  let Bsym := e * (n+1:ℝ) * (n * Fixed.intervalB)
  (∑' p, D.lengthPrime Y p) ≤
    Δ * (Bsym - e * gram n) + (∑ k, R (D.scalar k) / e * B (D.scalar k)) +
    e * (∑' p, metricFlags T n p) + D.packetCosts +
    (D.rows.logdet + D.positiveFee t)

theorem positive_iff : D.PositiveStatement Y T t ↔ D.lengthStatement Y T t := by
  unfold PositiveStatement lengthStatement
  rw [D.positive_fee]

end Presentation

def PositiveComparison : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F], Imaginary F →
    ∀ x y : F, Nonrational x y → ∀ T : Family F, Wdata x y T → SlotStable x y T →
    ∀ n : ℕ, 0 < n → Even n →
    ∀ (P S L : Type) [Fintype P] [Fintype S] [Fintype L]
      (d : Presentation x y P S L n), d.Regular →
    ∀ Y : System F (Module.finrank ℚ F) n, d.ExactFamily Y T →
    ∀ t, d.positiveBound t → d.PositiveStatement Y T t

theorem length_of_positive (hc : PositiveComparison) : LengthComparison := by
  apply source_iff.mp
  intro K _ _ _ hi x y hn T ht hs n hp he P S L _ _ _ d hr Y hy t h
  exact (d.positive_iff Y T t).mp (hc K hi x y hn T ht hs n hp he P S L d hr Y hy t
    (d.positive_bound t h))

#print axioms Presentation.positive_bound
#print axioms Presentation.positive_fee
#print axioms Presentation.positive_iff
#print axioms length_of_positive
end
end Global366.SlotEnergy
