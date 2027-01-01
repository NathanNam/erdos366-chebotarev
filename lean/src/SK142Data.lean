import SK141Joint
import SK140Rows

/-! Fixed data at Spectral 12519–12540 after padding at 13571–13631.
The scale and all integral rows are fixed before the packet limit. -/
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

structure Stage where
  family : Family E
  Y : System E (Module.finrank ℚ E) n
  a : ↥d.positiveMass → E
  rows : Matrix (Padded d) (Coord n S) (𝓞 E)
  xOrd : Padded d ≃ Fin (Fintype.card (Padded d))
  yOrd : Coord n S ≃ Fin (Fintype.card (Coord n S))
  readAt : TestIndex d ≃ Current d
  pr : Finset Nat.Primes

variable (b : Stage d)

/-- Integral rescaling on active rows, arbitrary integral filler and an
identity block. The zero-order rows of the presentation are omitted. -/
def padded : Prop :=
  (∀ i : ↥d.positiveMass, b.a i ≠ 0 ∧
    ∀ j, (b.rows (.inl i) j : E) = b.a i * d.rows.packetRows i.val j) ∧
  (∀ i j, b.rows (.inr (.inr i)) j = if i = j then 1 else 0) ∧
  rowConditions d b.rows

/-- Monomial index i records the exponent of the first flag row.
The source row j has i=n-j, so larger i is read earlier. -/
def ordered : Prop :=
  (∀ i j, d.form.priority (block i) < d.form.priority (block j) → b.yOrd i < b.yOrd j) ∧
  (∀ i j : Fin (n+1), i < j → b.yOrd (.inl j) < b.yOrd (.inl i)) ∧
  ∀ i j, i < j ↔ pureBefore d b.xOrd b.yOrd (b.readAt i) (b.readAt j)

/-- The denominator changes even though the leading rows do not. -/
def transformedDet (g : Gal(E/ℚ)) (u : ℝ) : E :=
  d.rows.multDet g u / ∏ i : ↥d.positiveMass, b.a i ^ counts d.marked i.val g u

def support : Prop :=
  b.pr.Nonempty ∧ ∀ p ∉ b.pr, ∀ v : PPlace E p.val,
    (b.family p v).w = 0 ∧
    vol p (Jet.integrand (b.Y p v)) = 0 ∧
    (∀ j, fullContactAt (d.mesh.z 0) d.mesh.M v (d.scalar j) = 0) ∧
    (∀ i : ↥d.positiveMass,
      fullContactAt (d.mesh.z 0) d.mesh.M v (counts d.marked i.val) = 0 ∧
      ∀ l, fullContactAt (d.mesh.z 0) d.mesh.M v (SlotEnergy.indicator d.marked i.val l) = 0) ∧
    (∀ (g : Gal(E/ℚ)) (m : Fin d.mesh.N) (u : ℝ),
      u ∈ Set.Ioo (d.mesh.z m.val) (d.mesh.z (m.val+1)) →
        v.val.abv (g (transformedDet d b g u)) = 1)

def inputs : Prop :=
  Wdata x y b.family ∧ GainLink.SlotStable x y b.family ∧ d.ExactFamily b.Y b.family ∧
    padded d b ∧ ordered d b ∧ support d b

def w (p : Nat.Primes) (v : PPlace E p.val) : Coord n S → ℝ :=
  Sum.elim (fun i => (b.family p v).w * Real.log p.val * ((i.val : ℝ) - (n:ℝ)/2))
    (fun _ => 0)

def tCoord (t : Option S → ℝ) (i : Coord n S) : ℝ := t (block i)

def gaps (D : ℝ) (t : Option S → ℝ) : Prop :=
  ∀ h : Option S, ∀ z : ℝ,
    (z = 0 ∨ ∃ k, d.form.priority h < d.form.priority k ∧ z = t k) →
    D < t h - z ∧ 0 < t h - z ∧
    ∀ p ∈ b.pr, ∀ v : PPlace E p.val, ∀ i, ∀ k : Option S,
      2 + 2 * |w d b p v i| + 2 * ShortRows.delta d k < t h - z

def high (t : Option S → ℝ) (U : ℝ) : Prop :=
  0 < U ∧ ∀ h, ∀ p ∈ b.pr, ∀ v : PPlace E p.val, ∀ i,
    t h + 1 + |w d b p v i| < U

def calibrated (U : ℝ) (sys : WindowPrice.System E) (q : ∀ G : ℕ, Plan d G) : Prop :=
  paired sys ∧ common d sys b.pr q ∧
  tests d b.rows b.xOrd b.yOrd sys b.pr U (fun G => XZ d (q G)) (fun G => first d (q G))

end
end Erdos366.Skeleton.Neutral
