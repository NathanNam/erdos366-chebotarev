import SK146Fit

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

structure PortPlan : Prop where
  places : ∀ p, ∀ hp : p ∈ b.pr, ∀ v : PPlace E p.val,
    priorEstimate d b sys q p v ∧ portTail d b t U p v q hp ∧ coldEstimate d b t U sys q p v
  change : changeAtZero d b t U sys q
  old : oldEstimate d b sys q
  price : priceEstimate d b t U sys q
  fee : feeEstimate d q

theorem toProbePlan (hc : calibrated d b U sys q) (h : PortPlan d b t U sys q) : ProbePlan d b t U sys q := by
  refine ⟨?_,h.change,h.old,h.price,h.fee⟩
  intro p hp v
  obtain ⟨h₀,h₁,h₂⟩ := h.places p hp v
  exact ⟨h₀,toProbeTail d b t U p v hp sys q hc h₁,h₂⟩

def portWitness : Prop :=
  ∃ (t : Option S → ℝ) (U : ℝ) (sys : WindowPrice.System E) (q : ∀ G : ℕ, Plan d G),
    gaps d b 0 t ∧ high d b t U ∧ calibrated d b U sys q ∧
    neutralAt d b t U sys q ∧ bothDepths d b t U sys q ∧ PortPlan d b t U sys q

theorem graphPortsSelected (hs : support d b) (hd : determinantSum d b) (h : portWitness d b) :
    graphRR d b := by
  obtain ⟨t,U,sys,q,hg,hu,hc,hn,hr,ha⟩ := h
  exact graphWitness d b hs hd ⟨t,U,sys,q,hg,hu,hc,hn,hr,toProbePlan d b t U sys q hc ha⟩

def portBounds : Prop :=
  ∃ D : ℝ, ∀ t : Option S → ℝ, gaps d b D t →
    ∃ U₀ : ℝ, ∀ U : ℝ, U₀ < U → high d b t U →
    ∀ (sys : WindowPrice.System E) (q : ∀ G : ℕ, Plan d G),
      calibrated d b U sys q → PortPlan d b t U sys q

theorem graphPorts (hc : calibration74) (hn : neutral88) (hr : calls89)
    (hi : Imaginary E) (hxy : Nonrational x y) (hn0 : 0 < n) (he : Even n)
    (hd : d.Regular) (hb : inputs d b)
    (hdet : determinantSum d b) (hplan : portBounds d b) :
    graphRR d b := by
  apply graphProbes d b hc hn hr hi hxy hn0 he hd hb hdet
  obtain ⟨D,h⟩ := hplan
  refine ⟨D,fun t ht => ?_⟩
  obtain ⟨U₀,g⟩ := h t ht
  exact ⟨U₀,fun U hu hcap sys q ha =>
    toProbePlan d b t U sys q ha (g U hu hcap sys q ha)⟩

end
end Erdos366.Skeleton.Neutral
