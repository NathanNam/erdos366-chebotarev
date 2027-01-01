import SK140Read

/-! The cost clause of Spectral 7.21 on the alphabet passed to 7.4.
This predicate is on readings. It does not assert their existence. -/
namespace Erdos366.Skeleton.Calibration
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths
open Global366 Global366.SlotEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8400

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n)

abbrev Alphabet := Letters (Padded d) (Coord n S)
abbrev Count := Fintype.card (Alphabet d)
abbrev Rows := Matrix (Fin (Count d)) (Alphabet d) (𝓞 E)

/-- Last pivots: a combination supported on the marked x coordinates
when expressed on the original columns. The identity for R is deliberate.
Mesh cells refine maximal intervals. -/
def deduction (M : Rows d) (i : Fin (Count d)) : ℝ :=
  ∑ g : Gal(E/ℚ), ∑ m : Fin d.mesh.N,
    let lo := d.mesh.z m.val
    let hi := d.mesh.z (m.val+1)
    let u := (lo+hi)/2
    ∑ a : Fin (Fintype.card L),
      if i ∈ pivots (jetSubspace d M 1 g u (a.val+1)) then Real.log (hi/lo) else 0

variable {G : ℕ} (r : Readings E (Alphabet d) G)

def prediction (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes) (l : ℕ)
    (M : Rows d) (h : Fin (Count d) → ℝ) : ℝ :=
  let scale : Alphabet d → ℝ := factors (scaledMass d) (reserveDepth d p₀ G)
  ∑ i, h i * (fee r pr l + gamma M scale (· < ·) i - deduction d M i)

def discrepancy (sys : WindowPrice.System E) (p₀ : ℕ → ℕ)
    (pr : Finset Nat.Primes) (M : Rows d) (h : Fin (Count d) → ℝ) : ℝ :=
  prefixMean G fun l =>
    increment r sys pr l M h - prediction d r p₀ pr l M h

/-- Literal signed mean followed by one absolute value. This is a property
of the chosen sequence, shared before the uniform quantifiers. -/
def costClause (sys : WindowPrice.System E) (p₀ : ℕ → ℕ)
    (pr : Finset Nat.Primes) (cap : ℝ)
    (q : ∀ G : ℕ, Readings E (Alphabet d) G) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ G : ℕ in atTop,
    ∀ M : Rows d, Function.Bijective M.mulVec →
      boundedEntries M (Real.exp ((G:ℝ)^2)) →
      ∀ h : Fin (Count d) → ℝ, Antitone h → (∀ i, 0 ≤ h i ∧ h i ≤ cap) →
        |discrepancy d (q G) sys p₀ pr M h| ≤ ε

/-- Interior shortfall used at 11643–11656. Each candidate may have a
different matrix, common to all prefixes. No combined absolute value
and no reverse inequality are implied by this requirement. -/
def candidateLoss (sys : WindowPrice.System E) (p₀ : ℕ → ℕ)
    (pr : Finset Nat.Primes) (cap : ℝ)
    (q : ∀ G : ℕ, Fin (G^2) → Readings E (Alphabet d) G) : Prop :=
  ∀ h : Fin (Count d) → ℝ, StrictAnti h → (∀ i, 0 < h i ∧ h i < cap) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ G : ℕ in atTop,
      ∀ M : Fin (G^2) → Rows d, (∀ j, Function.Bijective (M j).mulVec ∧
        boundedEntries (M j) (Real.exp ((G:ℝ)^2))) →
      - (∑ j, discrepancy d (q G j) sys p₀ pr (M j) h) / ((G:ℝ)^2) ≤ ε

/-- The other side of the comparison. This only states the part of 7.20
on this subalphabet and at this matrix size. -/
def candidateUpper (sys : WindowPrice.System E) (p₀ : ℕ → ℕ)
    (pr : Finset Nat.Primes) (cap : ℝ)
    (q : ∀ G : ℕ, Fin (G^2) → Readings E (Alphabet d) G) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ G : ℕ in atTop, ∀ j : Fin (G^2),
    ∀ M : Rows d, Function.Bijective M.mulVec →
      boundedEntries M (Real.exp ((G:ℝ)^2)) →
      ∀ h : Fin (Count d) → ℝ, Antitone h → (∀ i, 0 ≤ h i ∧ h i ≤ cap) →
        discrepancy d (q G j) sys p₀ pr M h ≤ ε

end
end Erdos366.Skeleton.Calibration
