import JetReal
import EnergySimultaneous

/-! Express the remaining open weighted comparison using quotient
filtrations and the pre-existing scalar contact. The equivalence
does not prove either form of the comparison. -/
namespace Global366.SlotEnergy
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open MeasureTheory Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : Nat.Primes}
variable {P S L : Type} [Fintype P] [Fintype S] [Fintype L]
  {n : ℕ} {q : P → Profile (Aut K)} {f : S → Profile (Aut K)}
  {x y : K} {T : Family K}

namespace Presentation
variable (d : Presentation x y P S L n) (Y : System K (Module.finrank ℚ K) n)

def lengthPrime (p : Nat.Primes) :=
  ∑ v : PPlace K p.val, v.place.weight *
    (vol p (Jet.integrand (Y p v)) +
     ∑ k, fullContactAt (d.mesh.z 0) d.mesh.M v (d.scalar k))


theorem lengthPrime_eq (he : Even n) (p : Nat.Primes) :
    d.lengthPrime Y p = d.volumePrime Y p := by
  unfold lengthPrime volumePrime
  apply sum_congr rfl
  intro v _
  rw [Jet.integrated_eq _ he]

def lengthStatement (T : Family K) (t : (K →ₐ[ℚ] ℂ) → P → ℝ) : Prop :=
  let e : ℝ := Module.finrank ℚ K
  let Δ := (n:ℝ) * Fixed.intervalR
  let Bsym := e * (n+1:ℝ) * (n * Fixed.intervalB)
  (∑' p, d.lengthPrime Y p) ≤
    Δ * (Bsym - e * gram n) + (∑ k, R (d.scalar k) / e * B (d.scalar k)) +
    e * (∑' p, metricFlags T n p) + d.packetCosts +
    (d.rows.logdet + frameFee (counts d.marked) t)

def ByLength (T : Family K) : Prop :=
  ∀ t, WeightedBound d.rows t → d.lengthStatement Y T t


theorem byLength_iff (he : Even n) : d.ByLength Y T ↔ d.Weighted Y T := by
  unfold ByLength Weighted lengthStatement statement
  rw [funext (d.lengthPrime_eq Y he)]

end Presentation

def LengthComparison : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F], Imaginary F →
    ∀ x y : F, Nonrational x y → ∀ T : Family F, Wdata x y T → SlotStable x y T →
    ∀ n : ℕ, 0 < n → Even n →
    ∀ (P S L : Type) [Fintype P] [Fintype S] [Fintype L]
      (d : Presentation x y P S L n), d.Regular →
    ∀ Y : System F (Module.finrank ℚ F) n, RepresentsFamily Y x y T → d.ByLength Y T


theorem length_iff : LengthComparison ↔ WeightedComparison := by
  constructor
  · intro h F _ _ _ hi a b hn t hw hs k hk he A B C _ _ _ d hd Y hy
    exact (d.byLength_iff Y he).mp (h F hi a b hn t hw hs k hk he A B C d hd Y hy)
  · intro h F _ _ _ hi a b hn t hw hs k hk he A B C _ _ _ d hd Y hy
    exact (d.byLength_iff Y he).mpr (h F hi a b hn t hw hs k hk he A B C d hd Y hy)

theorem length_solution (hc : LengthComparison)
    (hp : ∀ a : ℕ, 2^60 < a → CoverPackets (-(a:ℤ))) (scan : Weighted93.Predecessors200) :
    ¬∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  cover_solution (length_iff.mp hc) hp scan

#print axioms Presentation.lengthPrime_eq
#print axioms Presentation.byLength_iff
#print axioms length_iff
#check length_solution
#print axioms length_solution
end
end Global366.SlotEnergy
