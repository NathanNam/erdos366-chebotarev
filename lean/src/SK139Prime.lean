import DE12Shared
import OAI.NumberTheory.Beal.Frobenius

/-!
Register entry W.W:chebotarev. These are propositions to be proved or used as
explicit hypotheses. The estimate remains an open proposition.
-/
namespace Erdos366.Skeleton.Prime
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped Classical Topology
open MeasureTheory Filter Real NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal
open Erdos366.BatchGate Erdos366.SingleRuns Erdos366.Phases
open Erdos366.UniformStep (grain pad)
variable {E : Type} [Field E] [NumberField E]

/-- Windows 8408–8413. The guard tests ramification over the whole rational
prime. The Frobenius chosen by the library acts by p-th power on residues. -/
def coefficient (S : Finset (Gal(E/ℚ))) (p : ℕ) : ℝ :=
  if ∀ v : FinPlace E, v.resPrime.val = p → v.e = 1 then
    ∑ v ∈ (FinPlace.finite_resPrime E p).toFinset,
      if frob v ∈ S then (v.deg : ℝ) / Module.finrank ℚ E else 0
  else 0

/-- Sum over p ≤ x, including an integral prime endpoint. -/
def logSum (S : Finset (Gal(E/ℚ))) (x : ℝ) : ℝ :=
  ∑ p ∈ Finset.range (⌊x⌋₊+1) with Nat.Prime p, coefficient S p * log p

/-- The membership test on J retains its precise endpoint convention. -/
def intervalSum (S : Finset (Gal(E/ℚ))) (J : Set ℝ) : ℝ :=
  ∑ p ∈ Finset.range (⌊sSup J⌋₊+1) with Nat.Prime p ∧ (p : ℝ) ∈ J,
    coefficient S p * (log p / p)

/-- Windows 8414–8428. Both remainders have the same positive exponent.
The two implicit constants are quantified before the subset, x and J. -/
def Estimates (S : Finset (Gal(E/ℚ))) (c C₁ C₂ : ℝ) : Prop :=
  (∀ x : ℝ, 2 ≤ x →
    |logSum S x - ((S.card : ℝ) / Module.finrank ℚ E) * x| ≤
      C₁ * (x * exp (-c * √(log x)))) ∧
  (∀ J : Set ℝ, J.Nonempty → Set.OrdConnected J → BddBelow J → BddAbove J →
    2 ≤ sInf J →
    |intervalSum S J - ((S.card : ℝ) / Module.finrank ℚ E) * (∫ t in J, (1 : ℝ) / t)| ≤
      C₂ * exp (-c * √(log (sInf J))))

/-- Full statement of Windows Lemma 9.6, 8406–8428, over project fields. -/
def Windows96 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F], 1 < Module.finrank ℚ F →
    ∃ c C₁ C₂ : ℝ, 0 < c ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ S : Finset (Gal(F/ℚ)), Estimates S c C₁ C₂

/-- The direct Spectral uses through weighted frames need all automorphisms
or an individual automorphism, including the identity in an auxiliary field. -/
def Spectral96 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F],
    (∀ φ : F →+* ℂ, ¬ ComplexEmbedding.IsReal φ) → 1 < Module.finrank ℚ F →
    ∃ c C₁ C₂ : ℝ, 0 < c ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ S : Finset (Gal(F/ℚ)), S = Finset.univ ∨ S.card = 1 → Estimates S c C₁ C₂

/-- Non-asymptotic data about the auxiliary sequence, plus its stated scale.
Compare fresh_source in CY11Raw.lean and Spectral 8951–8957. -/
def Auxiliary (F : Type) [Field F] [NumberField F] (P : Finset ℕ) (p₀ : ℕ → ℕ) : Prop :=
  Tendsto (fun G : ℕ => log (p₀ G) / (log (G : ℝ))^3) atTop (𝓝 1) ∧
  ∀ᶠ G : ℕ in atTop, (p₀ G).Prime ∧ p₀ G ∉ P ∧ Split F (p₀ G)

/-- Both ends closed, as in Spectral 10052. Every factor must be principal. -/
def PrincipalAt (F : Type) [Field F] [NumberField F]
    (P : Finset ℕ) (p₀ G : ℕ) (u : ℝ) (p : ℕ) : Prop :=
  p.Prime ∧ p ∉ P ∧ p ≠ p₀ ∧ Split F p ∧
  (∀ v : FinPlace F, v.resPrime.val = p → v.asIdeal.IsPrincipal) ∧
  u ≤ log p ∧ log p ≤ u + grain G

/-- The separate prime choice in Spectral 10049–10075. The comparison constants
a,b and the ground field precede the eventual threshold, then all targets. -/
def PrincipalIntervals : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F],
    (∀ φ : F →+* ℂ, ¬ ComplexEmbedding.IsReal φ) →
    ∀ (P : Finset ℕ), PrimeSet P → ∀ p₀ : ℕ → ℕ, Auxiliary F P p₀ →
    ∀ a b : ℝ, 0 < a → a ≤ b →
    ∀ᶠ G : ℕ in atTop, ∀ u : ℝ,
      (u ∈ Set.Icc (a * (log G)^8) (b * (log G)^8) ∨
        u ∈ Set.Icc (a * (G : ℝ)^6) (b * (G : ℝ)^6)) →
      ∃ p : ℕ, PrincipalAt F P (p₀ G) G u p

/-- Only the prime choices for the current grid and board. The modulus grid comes
first. Choose all period primes, including the joint one, before taking a board.
Each run prime is chosen once, outside both exclusions, before the candidate. -/
def BoardSupply : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F],
    (∀ φ : F →+* ℂ, ¬ ComplexEmbedding.IsReal φ) →
    ∀ (P : Finset ℕ), PrimeSet P → ∀ p₀ : ℕ → ℕ, Auxiliary F P p₀ →
    ∀ (k e : ℕ), 0 < e → ∀ C₀ : ℝ, 0 ≤ C₀ →
    ∀ᶠ G : ℕ in atTop, ∀ m : Circles k → ℕ, (∀ i, 0 < m i) →
      (Pairwise fun i j => Nat.Coprime (m i) (m j)) →
      (∀ i, target k G (log G) i ≤ pad G/100*m i ∧
             pad G/100*m i ≤ target k G (log G) i+1) →
    ∃ p : Circles k → ℕ,
      (∀ i, PrincipalAt F P (p₀ G) G (pad G/100*m i) (p i) ∧ Nonempty (PPlace F (p i))) ∧
      ∀ {β : Type} [Fintype β] (B : Board β F G k e), B.C ≤ C₀ →
        (∀ i, B.R i = log (p i)) →
        ∃ supply : Erdos366.Paths.Supply B,
          (∀ s, supply.p s = p (some s)) ∧
          ∀ s b, supply.q s b ∉ P ∧ supply.q s b ≠ p₀ G

end
end Erdos366.Skeleton.Prime
