import DMapWindow

/-! Open specialized forms of DgraphRR and the weighted-frame passage.
Definitions only. All prices use a presentation and explicit integral padding. -/
namespace Erdos366.DMap
open Global366 Global366.SlotEnergy Global366.SlotEnergy.Component
open Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.OpenRange
open Global366.GainLink Global366.GainLink.Packet
open Global366.RealLocal Global366.SymStep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith NumberField
open Profile366 Weighted93 Read366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 15000
variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
  {x y : F} {T : Family F} {n : ℕ}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L]

structure Padding (d : Presentation x y P S L n) where
  scale : P → F
  nz : ∀ j ∈ d.positiveMass, scale j ≠ 0
  integral : ∀ j ∈ d.positiveMass, ∀ k, IsIntegral ℤ (scale j * d.rows.packetRows j k)
  aux : Coord n S → Coord n S → F
  integralAux : ∀ i j, IsIntegral ℤ (aux i j)

variable (d : Presentation x y P S L n)
  (Y : System F (Module.finrank ℚ F) n) (W : Family F) (g : Padding d)

/-- Squared graph column norm in original coordinates. The identity padding
accounts for the second copy of the Euclidean term. -/
def graphSq (τ : F →ₐ[ℚ] ℂ) (w : Coord n S → ℂ) : ℝ :=
  2 * (∑ j, ‖w j‖^2) + (∑ i, ‖∑ j, τ (g.aux i j) * w j‖^2) +
    ∑ i ∈ d.positiveMass,
      Real.exp (-2 * B (counts d.marked i) / (Module.finrank ℚ F : ℝ)) *
        ‖∑ j, τ (g.scale i * d.rows.packetRows i j) * w j‖^2

/-- Dual description of the quotient by preceding blocks and rows. -/
def graphGS (b : Option S) (row : Coord n S → ℂ)
    (previous : (Coord n S → ℂ) → Prop) : ℝ :=
  (∑ τ : F →ₐ[ℚ] ℂ, Real.log (sSup {r : ℝ | ∃ w : Coord n S → ℂ,
    graphSq d g τ w ≤ 1 ∧
    (∀ j, d.form.priority (block j) < d.form.priority b → w j = 0) ∧
    previous w ∧ r = ‖∑ j, row j * w j‖})) / (Module.finrank ℚ F : ℝ)

def symCoord (i : Fin (n+1)) (j : Coord n S) : ℂ :=
  if j = .inl i then 1 else 0

def scalarCoord (s : S) (j : Coord n S) : ℂ :=
  if j = .inr s then 1 else 0

def symLog : ℝ :=
  ∑ i : Fin (n+1), graphGS d g none (symCoord i)
    (fun w => ∀ j : Fin (n+1), i < j → w (.inl j) = 0)

def flagRow (f : Fontaine93.Flag) (i : Fin (n+1)) : Coord n S → ℂ :=
  Sum.elim (fun j => entry n i.val j.val (f.i:ℂ) f.j f.k f.l) (fun _ => 0)

def flagLog (f : Fontaine93.Flag) (i : Fin (n+1)) : ℝ :=
  graphGS d g none (flagRow f i)
    (fun w => ∀ j : Fin (n+1), i < j → (∑ k, flagRow f j k * w k) = 0)

def graphFlags (p : Nat.Primes) : ℝ :=
  ∑ v : PPlace F p.val, v.place.weight * ∑ i : Fin (n+1),
    (W p v).w * Real.log p.val * ((i.val:ℝ) - n/2) * flagLog d g (W p v).f i

def graphMain : ℝ :=
  let e : ℝ := Module.finrank ℚ F
  (n * Fixed.intervalR) * (e * (n+1:ℝ) * (n * Fixed.intervalB) - e * symLog d g) +
    ∑ s, R (d.scalar s) / e *
      (B (d.scalar s) - e * graphGS d g (some s) (scalarCoord s) (fun _ => True))

def packetContact : ℝ := ∑ j, d.mesh.C (counts d.marked j)

def leafEnergy : ℝ :=
  ∑ j, ∑ l, d.mesh.value (indicator d.marked j l) / ((2:ℝ)^d.depth l)⁻¹

def scaledDet : ℝ :=
  d.rows.logdet - ∑ j ∈ d.positiveMass, R (counts d.marked j) * RowSystem.avgLog (g.scale j)

/-- RHS of eq:DgraphRR for the scaled, padded rows. No -B_i R_i / e yet. -/
def graphPrice : ℝ :=
  graphMain d g + Module.finrank ℚ F * (∑' p, graphFlags d W g p) +
    leafEnergy d + packetContact d + scaledDet d g

def paid : ℝ :=
  let e : ℝ := Module.finrank ℚ F
  let Δ := (n:ℝ) * Fixed.intervalR
  let Bsym := e * (n+1:ℝ) * (n * Fixed.intervalB)
  Δ * (Bsym - e * gram n) + (∑ k, R (d.scalar k) / e * B (d.scalar k)) +
    e * (∑' p, metricFlags W n p) + d.packetCosts +
    (d.rows.logdet + frameFee (counts d.marked) (fun _ _ => d.Λ⁻¹))

/-- §8.6, only the needed one-sided price approximation at one tolerance. -/
def Fit (ρ : ℝ) : Prop :=
  ∃ g : Padding d, graphPrice d W g ≤ paid d W + ρ * (Module.finrank ℚ F * Orders.J n)

/-- §§8.2–8.5, one padded graph at one specified tolerance. -/
def GraphAt (η : ℝ) : Prop :=
  (∑' p, d.lengthPrime Y p) ≤ graphPrice d W g + η * (Module.finrank ℚ F * Orders.J n)

/-- If proceeding via integral spanning rows, the fit and the comparison
must hold for the SAME padding. η and ρ allocate one combined budget. -/
def Matched (b : ℝ) : Prop :=
  ∃ (g : Padding d) (η : ℝ), GraphAt d Y W g η ∧
    graphPrice d W g ≤ paid d W + (b-η) * (Module.finrank ℚ F * Orders.J n)

#check graphPrice
#check Fit
#check GraphAt
#check Matched
#check Global366.SymStep.eval_entry
#check Global366.GainLink.metricFlags_eq
#check Global366.GainLink.gram_eq
#check RowSystem.levelDet_ne
#check RowSystem.balanced
#check Presentation.mass
#check Presentation.lengthPrime_eq
#check Presentation.exact_family
#check Global366.GainLink.slotStable_iff
end
end Erdos366.DMap
