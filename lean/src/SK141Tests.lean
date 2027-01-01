import SK140Cost

/-! Spectral 7.4, the cost conclusions (3) and (4) for one shared choice
of readings. The source conditions on the input rows are separate. -/
namespace Erdos366.Skeleton.Calibration
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths
open Global366 Global366.SlotEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n)
  (rows : Matrix (Padded d) (Coord n S) (𝓞 E))
  (xOrd : Padded d ≃ Fin (Fintype.card (Padded d)))
  (yOrd : Coord n S ≃ Fin (Fintype.card (Coord n S)))

/-- Only the first group in Padded can be marked. Endpoints are omitted. -/
def rowConditions : Prop :=
  Submodule.span E (Set.range (fun i : Padded d => fun j : Coord n S =>
    (rows i j : E))) = ⊤ ∧
  ∀ (g : Gal(E/ℚ)) (m : Fin d.mesh.N) (u : ℝ),
    u ∈ Set.Ioo (d.mesh.z m.val) (d.mesh.z (m.val+1)) →
      LinearIndependent E (fun i : {i : ↥d.positiveMass // 0 < counts d.marked i.val g u} =>
        fun j : Coord n S => (rows (Sum.inl i.val) j : E))

/-- V_a on the y columns, reindexed in reading order. -/
def pureLayer (g : Gal(E/ℚ)) (u : ℝ) (a : ℕ) :
    Submodule E (Fin (Fintype.card (Coord n S)) → E) :=
  Submodule.span E {r | ∃ i : ↥d.positiveMass, a ≤ counts d.marked i.val g u ∧
    r = fun j => (rows (Sum.inl i) (yOrd.symm j) : E)}

/-- Logarithmic measure of the last-pivot slots with multiplicity. -/
def pureBeta (j : Coord n S) : ℝ :=
  ∑ g : Gal(E/ℚ), ∑ m : Fin d.mesh.N,
    let lo := d.mesh.z m.val
    let hi := d.mesh.z (m.val+1)
    let u := (lo+hi)/2
    ∑ a : Fin (Fintype.card L),
      if yOrd j ∈ pivots (pureLayer d rows yOrd g u (a.val+1))
      then Real.log (hi/lo) else 0

abbrev Current := Padded d ⊕ Coord n S

abbrev TestIndex := Fin (Fintype.card (Current d))

def pureBasis : Matrix (Current d) (Current d) (𝓞 E) :=
  Matrix.of fun i j => match i, j with
    | .inl k, .inl l => if k = l then 1 else 0
    | .inl k, .inr l => -rows k l
    | .inr _, .inl _ => 0
    | .inr k, .inr l => if k = l then 1 else 0

def pureBefore (i j : Current d) : Prop :=
  match i, j with
    | .inl k, .inl l => xOrd k < xOrd l
    | .inl _, .inr _ => True
    | .inr _, .inl _ => False
    | .inr k, .inr l => yOrd k < yOrd l

/-- The first copy is split into x and y in Alphabet, the second is a pair. -/
def mixedRows (M : Matrix (TestIndex d) (Current d) (𝓞 E)) :
    Matrix (TestIndex d) (Alphabet d) (𝓞 E) :=
  Matrix.of fun i => Sum.elim (fun k => M i (.inl k))
    (Sum.elim (fun j => M i (.inr j)) (M i))

/-- Both predictors use S_x, with no reserve factor in the metric. -/
def testForecast {J : Type} [Fintype J] (M : Matrix J (Current d) (𝓞 E))
    (before : J → J → Prop) (b : ℝ) (h : J → ℝ) : ℝ :=
  let scale : Current d → ℝ := Sum.elim (fun i => Real.exp (scaledMass d i)) (fun _ => 1)
  ∑ j, h j * (b + gamma M scale before j)

/-- Average the signed discrepancies with the same rows and heights for
every prefix. The uniform quantifiers apply to the two tests together. -/
def tests (sys : WindowPrice.System E) (pr : Finset Nat.Primes) (cap : ℝ)
    (q : ∀ G : ℕ, Readings E (Alphabet d) G)
    (qX : ∀ G : ℕ, Readings E (Padded d ⊕ Coord n S) G) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ G : ℕ in atTop,
    (∀ H : ℝ, 0 ≤ H → H ≤ cap → ∀ t : Coord n S → ℝ,
      (∀ j, 0 ≤ t j ∧ t j ≤ H) → (∀ i j, yOrd i < yOrd j → t j ≤ t i) →
      let h : Current d → ℝ := Sum.elim (fun _ => H) t
      |prefixMean G (fun l =>
        increment (qX G) sys pr l (pureBasis d rows) h -
          (testForecast d (pureBasis d rows) (pureBefore d xOrd yOrd) (fee (qX G) pr l) h -
            ∑ j, t j * pureBeta d rows yOrd j))| ≤ ε) ∧
    (∀ M : Matrix (TestIndex d) (Current d) (𝓞 E),
      Function.Bijective M.mulVec → boundedEntries M G →
      ∀ h : TestIndex d → ℝ, Antitone h → (∀ i, 0 ≤ h i ∧ h i ≤ cap) →
      |prefixMean G (fun l =>
        increment (q G) sys pr l (mixedRows d M) h -
          testForecast d M (· < ·) (fee (q G) pr l) h)| ≤ ε)

end
end Erdos366.Skeleton.Calibration
