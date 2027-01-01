import SK143Large
import SK143Support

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

variable (sys : WindowPrice.System E) (q : ∀ G : ℕ, Plan d G)
  (p : Nat.Primes) (v : PPlace E p.val)

/-- Only the upper direction of Dprice is used. -/
def priceEstimate : Prop :=
  smallLE (coldPrice d b t U sys q)
    (fun G => -(widthMean d (q G) - logPrefix d b G) * rTotal d + graphBlocks d b)

/-- The same old log lengths occur on both sides. -/
def feeEstimate : Prop :=
  smallLE (fun G => archFee d (q G))
    (fun G => widthMean d (q G) * rTotal d + leafEnergy d + leafTotal d + oldTotal d (q G))

/-- These clauses are open. Sharing a plan is part of their type. -/
structure AtPlan : Prop where
  places : smallChecks d b t U sys q
  change : changeAtZero d b t U sys q
  old : oldEstimate d b sys q
  price : priceEstimate d b t U sys q
  fee : feeEstimate d q

/-- Spectral 13515–13559. Cancellation precedes the limit, so no
boundedness of the mean width, log prefix or old lengths is needed. -/
theorem cancel (hs : support d b) (hd : determinantSum d b)
    (hcal : calibrated d b U sys q) (hc : combinedAt d b t U sys q)
    (h : AtPlan d b t U sys q) : graphRR d b := by
  have hlo := (lowerSmall d b t U sys q hs hd hc h.places).add
    (allLarge d b t U sys q hs hcal hc h.change h.old)
  have hhi := h.price.add h.fee
  unfold graphRR
  apply le_of_forall_pos_le_add
  intro ε hε
  have he : 0 < ε/2 := by positivity
  obtain ⟨G,h₁,h₂,h₃⟩ := ((hlo _ he).and ((compareMeans d b t U sys q hcal hc).and
    (hhi _ he))).exists
  unfold localTarget at h₁
  linarith only [h₁,h₂,h₃]

/-- A single stage, with its field, weights and support fixed. The
gap threshold precedes t. The cap threshold may depend on t. -/
def planBounds : Prop :=
  ∃ D : ℝ, ∀ t : Option S → ℝ, gaps d b D t →
    ∃ U₀ : ℝ, ∀ U : ℝ, U₀ < U → high d b t U →
    ∀ (sys : WindowPrice.System E) (q : ∀ G : ℕ, Plan d G),
      calibrated d b U sys q → AtPlan d b t U sys q

/-- Conditional graph result. No conclusion about the frame limit
or the existence of an admissible stage is included. -/
theorem graphAt (hc : calibration74) (hn : neutral88) (hr : calls89)
    (hi : Imaginary E) (hxy : Nonrational x y) (hn0 : 0 < n) (he : Even n)
    (hd : d.Regular) (hb : inputs d b)
    (hdet : determinantSum d b) (hplan : planBounds d b) :
    graphRR d b := by
  obtain ⟨D,h⟩ := hplan
  obtain ⟨t,ht,f⟩ := shared d b hc hn hr hi hxy hn0 he hd hb D
  obtain ⟨U₀,g⟩ := h t ht
  obtain ⟨U,hu,hcap,sys,q,ha,hc'⟩ := f U₀
  exact cancel d b t U sys q hb.2.2.2.2.2 hdet ha hc' (g U hu hcap sys q ha)

end
end Erdos366.Skeleton.Neutral
