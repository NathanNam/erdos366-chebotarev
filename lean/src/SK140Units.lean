import SK139DepthUse

/-! Additional obligations at 11473–11485 and 11571–11594. These are
not part of the source statement of Lemma 7.22. No assumption is made. -/
namespace Erdos366.Skeleton.BasisUse
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith
open Erdos366.Skeleton.Depths Erdos366.BatchGate Erdos366.RingGate
open Global366 Global366.SlotEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 7200
variable {E : Type} [Field E] [NumberField E] {N : ℕ}
  {A B : Type} [Fintype A] [Fintype B]

/-- A nonzero scalar stays invertible in every required quotient. -/
def safe (p : ℕ) (z : E) : Prop :=
  z = 0 ∨ ∀ (v : PPlace E p) (g : Gal(E/ℚ)), v.val.abv (g z) = 1

/-- A chosen forward expression in the actual original coordinates.
The row on a marked x label before multiplication by RM is obtained by
solving for that coordinate. Its contribution from U is moved to Y₀. -/
def forwardUse (p : ℕ) (W : Matrix (Fin N) A (𝓞 E))
    (U : Matrix (Fin N) B (𝓞 E)) (xmark : A → Prop)
    (h : Fin N → ℝ) (w : ℝ) (v : Fin N → E) : Prop :=
  ∃ (c z : Fin N → E),
    (∀ j, v j = c j + z j ∧ safe p (c j) ∧ safe p (z j) ∧ (h j < w → c j = 0)) ∧
    (∀ a, let t := ∑ j, z j * (W j a : E)
          safe p t ∧ (¬ xmark a → t = 0)) ∧
    (∀ b, safe p (∑ j, z j * (U j b : E)))

/-- After x has been deleted, r consists of the extra readings on
the unmarked letters followed by the auxiliary letters. For each positive
gain, express a unit-normalized last-pivot row using only available readings.
Division by the last pivot is absorbed into the combination coefficients.
Only the participating rows need a pivot, and equal gains are allowed. -/
def sweepUse (p : ℕ) (r : Matrix (Fin N) A E) (gain : Fin N → ℝ)
    (order : A ≃ Fin (Fintype.card A)) : Prop :=
  let I := {i // 0 < gain i}
  ∃ (last : I → A) (c : I → Fin N → E), Function.Injective last ∧
    ∀ i, (∀ j, safe p (c i j) ∧ (gain j < gain i.val → c i j = 0)) ∧
      let out := fun a => ∑ j, c i j * r j a
      out (last i) = 1 ∧ ∀ a, safe p (out a) ∧ (order (last i) < order a → out a = 0)

variable {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ} {x y : E}

/-- Same basis for both endpoints and the sweep. The first six clauses
inside the pointwise assertion reproduce the same depth requirements. -/
def oneLayer (d : Presentation x y P S L n) (p : ℕ)
    (M : Matrix (Fin N) (Letters (Padded d) (Coord n S)) (𝓞 E))
    (R : Matrix (Fin N) (Fin N) (𝓞 E)) (U : Matrix (Fin N) (Extra (Padded d)) (𝓞 E))
    (g : Gal(E/ℚ)) (u : ℝ) (a : ℕ) (H : ℝ) (h : Fin N → ℝ) : Prop :=
  let V := jetSubspace d M R g u a
  let W := R * M
  let W₀ := appendCols (W.submatrix id (Sum.inr : Tail (Padded d) (Coord n S) → _)) U
  let mark := fun t => ∃ i : ↥d.positiveMass, t = Sum.inl (Sum.inl i) ∧
    a ≤ counts d.marked i.val g u
  ∃ (v : Module.Basis (Fin N) E (Fin N → E)) (w : Fin N → ℝ),
    (∀ i, first (v i) i ∧ h i ≤ w i ∧ w i ≤ H ∧
      v i ∈ forward V H h (w i) ∧ v i ∈ reverse E H h (H - h i) ∧
      0 ≤ (w i - h i)/2 ∧ (w i - h i)/2 ≤ H/2) ∧
    (∑ i, (w i - h i)/2) = (∑ j ∈ pivots V, (H - h j))/2 ∧
    (∀ i, h i < w i → (∀ j, safe p (v i j)) ∧ forwardUse p W U mark h (w i) (v i)) ∧
    let r := Matrix.of fun i c => ∑ j, v i j * (W₀ j c : E)
    ∀ ord, sweepUse p r (fun i => (w i - h i)/2) ord

/-- Extra arithmetic task in the one-copy proof. The bound and the
strict depths are fixed before G. The column order is allowed to vary. -/
def forPresentation (d : Presentation x y P S L n) : Prop :=
  let N := Fintype.card (Letters (Padded d) (Coord n S))
  ∀ (C H : ℝ) (h : Fin N → ℝ), 0 < C → StrictAnti h → (∀ i, 0 < h i ∧ h i < H) →
  ∀ᶠ G : ℕ in atTop, ∀ p : ℕ, p.Prime → Split E p → (G:ℝ)^6/2 ≤ Real.log p →
    ∀ M : Matrix (Fin N) (Letters (Padded d) (Coord n S)) (𝓞 E),
    Function.Bijective M.mulVec → boundedEntries M (Real.exp ((G:ℝ)^2)) →
    ∀ q : Fin N → ℕ, admissiblePrimes E G q →
    ∀ (R : Matrix (Fin N) (Fin N) (𝓞 E)) (U : Matrix (Fin N) (Extra (Padded d)) (𝓞 E)),
      (∀ i j, i < j → R i j = 0) → (∀ i, R i i = (q i : 𝓞 E)) →
      boundedEntries R (Real.exp (C * (G:ℝ)^3)) → boundedEntries U C →
      (∀ j, ∀ v : PPlace E (q j),
        fullAt v.val (appendCols ((R*M).submatrix id
          (Sum.inr : Tail (Padded d) (Coord n S) → _)) U)) →
      ∀ (g : Gal(E/ℚ)) m, m < d.mesh.N →
      ∀ u ∈ Set.Ioo (d.mesh.z m) (d.mesh.z (m+1)),
      ∀ a : ℕ, 1 ≤ a → a ≤ Fintype.card L → oneLayer d p M R U g u a H h

def jetObligation : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E], Imaginary E →
    ∀ x y : E, Nonrational x y → ∀ n : ℕ, 0 < n → Even n →
    ∀ (P S L : Type) [Fintype P] [Fintype S] [Fintype L]
      (d : Presentation x y P S L n), d.Regular → forPresentation d

end
end Erdos366.Skeleton.BasisUse
