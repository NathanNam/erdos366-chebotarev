import SK142Result

/-! Spectral 13549–13559 on a fixed, integral, padded stage. The local
terms have no place weights inside them. No graph comparison is assumed. -/
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet
open Global366.RealLocal MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8100

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n) (b : Stage d)

/-- Logarithmic mass Q_h integrated against du/u. -/
def graphB (h : Option S) : ℝ :=
  B (fun (g : Gal(E/ℚ)) u => ∑ i, ShortRows.orders d h g u i)

/-- Scale on X used before projecting off the difference forms. -/
def graphScale : Current d → ℝ :=
  Sum.elim (fun i => Real.exp (scaledMass d i)) (fun _ => 1)

/-- The identity basis on h in its graph quotient. The index set of
the sum is the y coordinates of h, with all earlier blocks projected out. -/
def graphG (h : Option S) : ℝ :=
  (∑ j : Coord n S, if block j = h then
    gamma (pureBasis d b.rows) (graphScale d) (pureBefore d b.xOrd b.yOrd) (.inr j)
    else 0) / Module.finrank ℚ E

/-- Weights include log p. The numerator sums over embeddings, before
division by e. The inverse enumeration locates row j in the full test. -/
def graphFlag (p : Nat.Primes) (v : PPlace E p.val) : ℝ :=
  (∑ j : Coord n S, w d b p v j *
    gamma (localBasis d b p v) (graphScale d) (· < ·) (b.readAt.symm (.inr j))) /
      Module.finrank ℚ E

/-- Symmetric block with real shifts and all scalar contact blocks. -/
def graphVolume (p : Nat.Primes) (v : PPlace E p.val) : ℝ :=
  vol p (Jet.integrand (b.Y p v)) +
    ∑ k, fullContactAt (d.mesh.z 0) d.mesh.M v (d.scalar k)

def packetContactAt (p : Nat.Primes) (v : PPlace E p.val) : ℝ :=
  ∑ i : ↥d.positiveMass,
    fullContactAt (d.mesh.z 0) d.mesh.M v (counts d.marked i.val)

/-- Multiplicity determinant for these integral packet rows. The
automorphism acts on the quotient, including the scaling factors. -/
def graphNu (p : Nat.Primes) (v : PPlace E p.val) : ℝ :=
  ∑ g : Gal(E/ℚ), ∫ u in Set.Ioi (0:ℝ),
    -Real.log (v.val.abv (g (transformedDet d b g u))) / u^2

def graphLog : ℝ :=
  ∑ g : Gal(E/ℚ), ∫ u in Set.Ioi (0:ℝ),
    RowSystem.avgLog (transformedDet d b g u) / u^2

def graphLeft : ℝ :=
  ∑ p ∈ b.pr, ∑ v : PPlace E p.val, v.place.weight * graphVolume d b p v

def graphFlags : ℝ :=
  (Module.finrank ℚ E : ℝ) *
    ∑ p ∈ b.pr, ∑ v : PPlace E p.val, v.place.weight * graphFlag d b p v

def graphBlocks : ℝ :=
  ∑ h : Option S, ShortRows.delta d h * (graphB d h - Module.finrank ℚ E * graphG d b h)

def packetContacts : ℝ :=
  ∑ i : ↥d.positiveMass, d.mesh.C (counts d.marked i.val)

def leafEnergy : ℝ :=
  ∑ i : ↥d.positiveMass, ∑ l : L, d.mesh.value (SlotEnergy.indicator d.marked i.val l) / share d l

/-- Graph inequality, before changing metrics or sending the row scales to infinity. -/
def graphRR : Prop :=
  graphLeft d b ≤ graphBlocks d b + graphFlags d b + leafEnergy d +
    packetContacts d + graphLog d b

end
end Erdos366.Skeleton.Neutral
