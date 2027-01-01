import UnfoldSourceExact

/-! The sole local presentation needed in the comparison may have one
fixed pair of rows at each finite place. -/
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
variable {Y Z : System K (Module.finrank ℚ K) n}

theorem length_independent (ht : Wdata x y T) (he : Even n)
    (hy : RepresentsFamily Y x y T) (hz : RepresentsFamily Z x y T) :
    D.lengthPrime Y = D.lengthPrime Z := by
  funext p
  rw [D.lengthPrime_eq Y he,D.lengthPrime_eq Z he,D.volumePrime_eq Y,
    D.volumePrime_eq Z,power_independent Y ht hy hz he]

theorem byLength_independent (ht : Wdata x y T) (he : Even n)
    (hy : RepresentsFamily Y x y T) (hz : RepresentsFamily Z x y T) :
    D.ByLength Y T ↔ D.ByLength Z T := by
  unfold ByLength lengthStatement
  rw [D.length_independent ht he hy hz]

end Presentation

def SourceComparison : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F], Imaginary F →
    ∀ x y : F, Nonrational x y → ∀ T : Family F, Wdata x y T → SlotStable x y T →
    ∀ n : ℕ, 0 < n → Even n →
    ∀ (P S L : Type) [Fintype P] [Fintype S] [Fintype L]
      (d : Presentation x y P S L n), d.Regular →
    ∀ Y : System F (Module.finrank ℚ F) n, d.ExactFamily Y T → d.ByLength Y T

theorem source_iff : SourceComparison ↔ LengthComparison := by
  constructor
  · intro F K _ _ _ hi x y hn T ht hs n hp he P S L _ _ _ d hr Y hy
    obtain ⟨Z,hz⟩ := d.exact_family ht
    exact (d.byLength_independent ht he (d.represents hz) hy).mp
      (F K hi x y hn T ht hs n hp he P S L d hr Z hz)
  · intro F K _ _ _ hi x y hn T ht hs n hp he P S L _ _ _ d hr Y hy
    exact F K hi x y hn T ht hs n hp he P S L d hr Y (d.represents hy)

#print axioms Presentation.length_independent
#print axioms Presentation.byLength_independent
#print axioms source_iff
end
end Global366.SlotEnergy
