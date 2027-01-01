import SK164Absorb
import SK163Count
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Prime Finset MeasureTheory Global366.SlotEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6400
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

/-- Number of unramified rational primes of the indicated class up to a
real endpoint. Each rational prime in the class occurs once. -/
def oldPrimeNumber (σ : Gal(E/ℚ)) (t : ℝ) : ℝ :=
  ((range (⌊t⌋₊+1)).filter (oldClassPrime σ)).card

omit [IsGalois ℚ E] in
theorem oldPrimeNumber_eq (σ : Gal(E/ℚ)) (t : ℝ) :
    oldPrimeNumber σ t =
      ∑ n ∈ range (⌊t⌋₊+1), if oldClassPrime σ n then (1:ℝ) else 0 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

/-- Input at one fixed field, in a sufficient form of the external
estimate cited in Windows 8430–8440. The auxiliary term is permitted,
not postulated to arise from a zero. Taking A = 0 covers its absence.
All choices precede t. The logarithmic integral is specified by its
derivative on a tail, without fixing its additive normalization. -/
def ExceptionalField (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ L : ℝ → ℝ, (∀ᶠ t : ℝ in atTop, HasDerivAt L (1 / Real.log t) t) ∧
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧
      ∀ σ : Gal(K/ℚ), ∃ c A C : ℝ, 0 < c ∧ 0 ≤ A ∧ 0 < C ∧
        ∀ᶠ t : ℝ in atTop,
          |oldPrimeNumber σ t -
            ((oldClass σ).card : ℝ) / (Module.finrank ℚ K : ℝ) * L t| ≤
            A * |L (t ^ β)| + C * t * Real.exp (-(c * Real.sqrt (Real.log t)))

/-- Scope for the full Windows statement. -/
def FixedExceptional : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], 1 < Module.finrank ℚ K →
    ExceptionalField K

/-- Only totally imaginary fields for the application. -/
def OldExceptional : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], Imaginary K → ExceptionalField K

omit [IsGalois ℚ E] in
theorem old_field_count (h : ExceptionalField E) (σ : Gal(E/ℚ)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      |(∑ n ∈ range (⌊t⌋₊+1), if oldClassPrime σ n then (1:ℝ) else 0) -
        ((oldClass σ).card : ℝ) / (Module.finrank ℚ E : ℝ) *
          (∫ u in (2:ℝ)..t, 1 / Real.log u)| ≤
        C * t * Real.exp (-(c * Real.sqrt (Real.log t))) := by
  obtain ⟨L,hL,β,hb,hb',hs⟩ := h
  obtain ⟨c,A,C,hc,hA,hC,he⟩ := hs σ
  obtain ⟨B,hB,hf⟩ := old_absorb (oldPrimeNumber σ) L _ β c A C hL hb hb' hA hC he
  exact ⟨c,B,hc,hB,by simpa only [oldPrimeNumber_eq] using hf⟩

theorem old_count_of_exceptional (h : OldExceptional) : OldClassCount := by
  intro K _ _ _ hi
  exact old_field_count (h K hi)

theorem old_of_fixedExceptional (h : FixedExceptional) : OldExceptional := by
  intro K _ _ _ hi
  let _ : IsTotallyComplex K := ⟨fun v => ⟨v.embedding, hi v.embedding, v.mk_embedding⟩⟩
  apply h K
  have hp := Module.finrank_pos (R := ℚ) (M := K)
  have he := IsTotallyComplex.finrank K
  omega

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.oldPrimeNumber
#print axioms Erdos366.Skeleton.Neutral.oldPrimeNumber_eq
#print axioms Erdos366.Skeleton.Neutral.ExceptionalField
#print axioms Erdos366.Skeleton.Neutral.FixedExceptional
#print axioms Erdos366.Skeleton.Neutral.OldExceptional
#print axioms Erdos366.Skeleton.Neutral.old_field_count
#print axioms Erdos366.Skeleton.Neutral.old_count_of_exceptional
#print axioms Erdos366.Skeleton.Neutral.old_of_fixedExceptional
