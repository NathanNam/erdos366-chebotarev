import UnfoldSourceFrame
import BQ78Degree
import BQ78Norm

/-! Register statement, Spectral 7.23, lines 11261–11285.
The conclusion below concerns one candidate. Its error is uniform over
the matrix and auxiliary split primes. No assertion of existence is made. -/
namespace Erdos366.Skeleton.Depths
open NumberField OAI.NumberTheory.Transcendence.Arith
open Erdos366.BatchGate Erdos366.RingGate
open Global366 Global366.SlotEnergy Global366.GainLink.Packet
open Filter
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 7000

variable {E : Type} [Field E] [NumberField E]
variable {J C : Type} [Fintype C]

/-- Concatenation keeps the old columns first. -/
def appendCols (A : Matrix J C (𝓞 E)) {B : Type} (U : Matrix J B (𝓞 E)) :
    Matrix J (C ⊕ B) (𝓞 E) :=
  Matrix.of fun i => Sum.elim (A i) (U i)

def fullAt (v : FinPlace E) (A : Matrix J C (𝓞 E)) : Prop :=
  LinearIndependent (IsLocalRing.ResidueField (IntegersAt v))
    (fun i j => residueMap v (A i j))

/-- Hermitian distance to the span of the preceding rows, then the
sum of the logs over all embeddings. The sum is not averaged.
The relation `before` distinguishes the two orders. -/
def gamma (A : Matrix J C (𝓞 E)) (scale : C → ℝ)
    (before : J → J → Prop) (j : J) : ℝ :=
  ∑ σ : E →ₐ[ℚ] ℂ,
    let a : J → EuclideanSpace ℂ C :=
      fun i => WithLp.toLp 2 (fun c => σ (A i c : E) * (scale c : ℂ))
    let V := Submodule.span ℂ {z | ∃ i, before i j ∧ z = a i}
    Real.log (Metric.infDist (a j) (V : Set (EuclideanSpace ℂ C)))

/-- Coordinates are x, then y, then the reserve copy of (x,y).
The projection onto `Tail` sets x to zero. -/
abbrev Tail (X Y : Type) := Y ⊕ (X ⊕ Y)
abbrev Letters (X Y : Type) := X ⊕ Tail X Y
abbrev Extra (X : Type) [Fintype X] := Fin (Fintype.card X + 1)

variable {X Y : Type} [Fintype X] [Fintype Y] {N : ℕ}

/-- Alphabet scaling of lines 11101–11103. Here b has already been divided by e. -/
def factors (b : X → ℝ) (D₀ : ℝ) : Letters X Y → ℝ :=
  Sum.elim (fun i => Real.exp (b i)) (Sum.elim (fun _ => 1) (fun _ => Real.exp (-D₀)))

def boundedEntries (A : Matrix J C (𝓞 E)) (bound : ℝ) : Prop :=
  ∀ i c (σ : E →ₐ[ℚ] ℂ), ‖σ (A i c : E)‖ ≤ bound

def admissiblePrimes (E : Type) [Field E] [NumberField E] (G : ℕ) (q : Fin N → ℕ) : Prop :=
  Function.Injective q ∧ ∀ j, (q j).Prime ∧ Split E (q j) ∧
    Real.exp ((G:ℝ)^3) ≤ (q j : ℝ) ∧ (q j : ℝ) ≤ 2 * Real.exp ((G:ℝ)^3)

/-- The leading rows of T are the reverse list. Its other rows are
the completion. Bijectivity is over the ring of integers itself. -/
def reverseCertificate (G : ℕ) (b : X → ℝ) (D₀ bound err : ℝ)
    (M : Matrix (Fin N) (Letters X Y) (𝓞 E)) (q : Fin N → ℕ) : Prop :=
  ∃ (R : Matrix (Fin N) (Fin N) (𝓞 E)) (U : Matrix (Fin N) (Extra X) (𝓞 E))
    (T : Matrix (Fin N ⊕ Extra X) (Letters X Y ⊕ Extra X) (𝓞 E)),
    (∀ i j, i < j → R i j = 0) ∧ (∀ i, R i i = (q i : 𝓞 E)) ∧
    boundedEntries U bound ∧ Function.Bijective T.mulVec ∧
    (∀ i c (σ : E →ₐ[ℚ] ℂ),
      Real.log (max 1 ‖σ (T i c : E)‖) ≤ bound * (G:ℝ)^3) ∧
    let A := appendCols (R * M) U
    let scale : Letters X Y → ℝ := factors b D₀
    (∀ i, T (Sum.inl (Fin.rev i)) = A i) ∧
    (∀ j, |gamma A (Sum.elim scale (fun _ => 1)) (fun i j => j < i) j -
      (gamma M scale (· < ·) j + (Module.finrank ℚ E : ℝ) * Real.log (q j))| ≤ err) ∧
    (∀ j, ∀ v : PPlace E (q j),
      fullAt v.val (appendCols (R * (M.submatrix id (Sum.inr : Tail X Y → Letters X Y))) U) ∧
      fullAt v.val (appendCols R (U.submatrix id (fun _ : Unit => (0 : Extra X)))))

/-- One copy and the entry bound with C = 1, as sufficient for
the pure and mixed tests at 11681–11715. The two constants in O(1)
and O(G³) can be replaced by their maximum. -/
def reverseAt (E : Type) [Field E] [NumberField E] (Y : Type) [Fintype Y]
    {X : Type} [Fintype X] (b : X → ℝ) (D₀ : ℕ → ℝ) : Prop :=
  let N := Fintype.card (Letters X Y)
  ∃ (bound : ℝ) (err : ℕ → ℝ), 0 < bound ∧ Tendsto err atTop (𝓝 0) ∧
    ∀ᶠ G : ℕ in atTop,
      ∀ M : Matrix (Fin N) (Letters X Y) (𝓞 E), Function.Bijective M.mulVec →
      boundedEntries M (Real.exp ((G:ℝ)^2)) →
      ∀ q : Fin N → ℕ, admissiblePrimes E G q → reverseCertificate G b (D₀ G) bound (err G) M q

variable {P S L : Type} [Fintype P] [Fintype S] [Fintype L]
  {n : ℕ} {x y : E}

/-- Active packets and two sets of empty packets from 13602–13605. -/
abbrev Padded (d : Presentation x y P S L n) :=
  ↥d.positiveMass ⊕ (Coord n S ⊕ Coord n S)

def scaledMass (d : Presentation x y P S L n) : Padded d → ℝ :=
  Sum.elim (fun j : ↥d.positiveMass => B (counts d.marked j.val) / Module.finrank ℚ E)
    (fun _ => 0)

def reserveDepth (d : Presentation x y P S L n) (p₀ : ℕ → ℕ) (G : ℕ) : ℝ :=
  ((Finset.univ.lcm fun l => (2:ℕ)^d.depth l : ℕ) : ℝ) * Real.log (p₀ G)

/-- Open 7.23 for the actual padded application. The fixed Galois field,
mark, presentation and the p₀ sequence precede the asymptotic estimates. -/
def reverseRows : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E], Imaginary E →
    ∀ x y : E, Nonrational x y →
    ∀ n : ℕ, 0 < n → Even n →
    ∀ (P S L : Type) [Fintype P] [Fintype S] [Fintype L]
      (d : Presentation x y P S L n), d.Regular →
    ∀ p₀ : ℕ → ℕ, Tendsto (fun G : ℕ => Real.log (p₀ G) / (Real.log G)^3) atTop (𝓝 1) →
      (∀ᶠ G : ℕ in atTop, (p₀ G).Prime ∧ Split E (p₀ G)) →
      reverseAt E (Coord n S) (scaledMass d) (reserveDepth d p₀)

end
end Erdos366.Skeleton.Depths
