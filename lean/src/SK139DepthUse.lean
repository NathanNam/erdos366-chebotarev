import SK139Depth
import SK139DepthReverse

/-! The two row subspaces used at Spectral 11451–11517.
Nothing here adds a coefficient bound to the conclusion of 7.22. -/
namespace Erdos366.Skeleton.Depths
open NumberField OAI.NumberTheory.Transcendence.Arith
open Erdos366.BatchGate Erdos366.RingGate
open Global366 Global366.SlotEnergy
open Filter
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 7000

variable {E : Type} [Field E] [NumberField E] {N : ℕ}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L]
  {n : ℕ} {x y : E}

/-- One nonempty jet layer or the zero subspace. The generators solve
r (R M) = e_x, equivalently r = e_x M⁻¹ R⁻¹ in the invertible case. -/
def jetSubspace (d : Presentation x y P S L n)
    (M : Matrix (Fin N) (Letters (Padded d) (Coord n S)) (𝓞 E))
    (R : Matrix (Fin N) (Fin N) (𝓞 E)) (g : Gal(E/ℚ)) (u : ℝ) (a : ℕ) :
    Submodule E (Fin N → E) :=
  Submodule.span E {r | ∃ i : ↥d.positiveMass, a ≤ counts d.marked i.val g u ∧
    ∀ c, (∑ j, r j * ((R * M) j c : E)) =
      if c = Sum.inl (Sum.inl i) then (1:E) else 0}

/-- Left kernel over the residue field. Taking the span of all solutions
specifies the same subspace without choosing a kernel generator. -/
def residueSubspace (v : FinPlace E) (R : Matrix (Fin N) (Fin N) (𝓞 E)) :
    Submodule (IsLocalRing.ResidueField (IntegersAt v))
      (Fin N → IsLocalRing.ResidueField (IntegersAt v)) :=
  Submodule.span _ {r | ∀ j, (∑ i, r i * residueMap v (R i j)) = 0}

/-- The two families use different fields. The coordinate index is common.
The input only uses the triangular form and diagonal primes of R. -/
def depthUses (d : Presentation x y P S L n) : Prop :=
  let N := Fintype.card (Letters (Padded d) (Coord n S))
  ∀ (G : ℕ) (M : Matrix (Fin N) (Letters (Padded d) (Coord n S)) (𝓞 E)),
    Function.Bijective M.mulVec → boundedEntries M (Real.exp ((G:ℝ)^2)) →
    ∀ q : Fin N → ℕ, admissiblePrimes E G q →
    ∀ R : Matrix (Fin N) (Fin N) (𝓞 E),
      (∀ i j, i < j → R i j = 0) → (∀ i, R i i = (q i : 𝓞 E)) →
      (∀ g : Gal(E/ℚ), ∀ m, m < d.mesh.N →
        ∀ u ∈ Set.Ioo (d.mesh.z m) (d.mesh.z (m+1)), ∀ a : ℕ, 1 ≤ a →
          matched (jetSubspace d M R g u a)) ∧
      (∀ j, ∀ v : PPlace E (q j), matched (residueSubspace v.val R))

/-- 7.22 restricted to the two subspace forms needed by Proposition 7.21. -/
def specializedDepths : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E], Imaginary E →
    ∀ x y : E, Nonrational x y →
    ∀ n : ℕ, 0 < n → Even n →
    ∀ (P S L : Type) [Fintype P] [Fintype S] [Fintype L]
      (d : Presentation x y P S L n), d.Regular → depthUses d

end
end Erdos366.Skeleton.Depths
