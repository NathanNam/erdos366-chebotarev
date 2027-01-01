import SK142Tests

/-! Two proposed specializations for the joint Section 8 consumer.
Keep each cutoff after its fixed inputs and before the varying test choices. -/
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Global366.RealLocal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8000

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
variable (b : Stage d) (t : Option S → ℝ) (U : ℝ)

/-- A fixed reciprocal bound from the smallest mesh endpoint and
smallest leaf share. No claim here that an old marker exists. -/
def reciprocalCap : ℝ := (2:ℝ) ^ (Finset.univ.sup d.depth) / d.mesh.z 0

def atLarge (a : Plan d G) (l : ℕ) (sys : WindowPrice.System E) : Prop :=
  ∀ p ∈ large d a, ∀ v : PPlace E p.val,
    reducedBound d a (onX d) sys b.pr l v.val
      (reciprocalCap d * Real.log p.val / p.val) 0 (plain d b t U a l)

def atSmall (a : Plan d G) (l : ℕ) (sys : WindowPrice.System E) : Prop :=
  ∀ p ∈ b.pr, ∀ v : PPlace E p.val,
    reducedBound d a id sys b.pr l v.val
      (jetLoss d * (G:ℝ)^60) ((G:ℝ)^60)
      (mixedTest d a b.pr l (localBasis d b p v) (localDepth d b t U p v))

def bothDepths (sys : WindowPrice.System E) (q : ∀ G : ℕ, Plan d G) : Prop :=
  ∀ᶠ G : ℕ in atTop, ready d U (q G) →
    ∀ l : ℕ, 1 ≤ l → l ≤ G^40 →
      atLarge d b t U (q G) l sys ∧ atSmall d b t U (q G) l sys

/-- Spectral 8.8 at the union actually used at 13530–13552.
No truth of the proposition is assumed in its definition. -/
def neutral88 : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E], Imaginary E →
    ∀ x y : E, Nonrational x y → ∀ n : ℕ, 0 < n → Even n →
    ∀ (P S L : Type) [Fintype P] [Fintype S] [Fintype L]
      (d : Presentation x y P S L n), d.Regular → ∀ b : Stage d, inputs d b →
    ∀ᶠ D : ℝ in atTop, ∀ t : Option S → ℝ, gaps d b D t →
    ∀ᶠ U : ℝ in atTop, high d b t U →
    ∀ (sys : WindowPrice.System E) (q : ∀ G : ℕ, Plan d G), calibrated d b U sys q →
      neutralAt d b t U sys q

/-- Spectral 8.9 only at its two calls on the same calibrated product.
Requires the reduced conclusions, not an estimate for arbitrary matrices. -/
def calls89 : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E], Imaginary E →
    ∀ x y : E, Nonrational x y → ∀ n : ℕ, 0 < n → Even n →
    ∀ (P S L : Type) [Fintype P] [Fintype S] [Fintype L]
      (d : Presentation x y P S L n), d.Regular → ∀ b : Stage d, inputs d b →
    ∀ᶠ D : ℝ in atTop, ∀ t : Option S → ℝ, gaps d b D t →
    ∀ᶠ U : ℝ in atTop, high d b t U →
    ∀ (sys : WindowPrice.System E) (q : ∀ G : ℕ, Plan d G), calibrated d b U sys q →
      bothDepths d b t U sys q

end
end Erdos366.Skeleton.Neutral
