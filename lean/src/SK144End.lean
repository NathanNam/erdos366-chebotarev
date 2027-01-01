import SK144Average
import SK144Couple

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

/-- Spectral 13384–13476. The prefix extension is fixed before G
and before the choice of limit model. T and D may depend on all three. -/
def attachments : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ᶠ G : ℕ in atTop, ∀ l : ℕ, 1 ≤ l → l ≤ G^40 →
    ∀ Z, jointReading d b t U p v (q G) l k Z

theorem exchange (hp : p ∈ b.pr) (hcal : calibrated d b U sys q)
    (h : attachments d b t U q p v) : exchangeEstimate d b t U sys q p v := by
  apply average d b t U sys q p v hp hcal
  obtain ⟨k,hk,he⟩ := h
  exact ⟨k,hk,he.mono fun G hG l hl hu =>
    fromJoint d b t U p v (q G) l k (hG l hl hu)⟩

structure CheckPlan : Prop where
  places : ∀ p ∈ b.pr, ∀ v : PPlace E p.val,
    priorEstimate d b sys q p v ∧ attachments d b t U q p v ∧ coldEstimate d b t U sys q p v
  change : changeAtZero d b t U sys q
  old : oldEstimate d b sys q
  price : priceEstimate d b t U sys q
  fee : feeEstimate d q

theorem checked (hc : calibrated d b U sys q) (h : CheckPlan d b t U sys q) :
    AtPlan d b t U sys q := by
  refine ⟨?_,h.change,h.old,h.price,h.fee⟩
  intro p hp v
  obtain ⟨h₁,h₂,h₃⟩ := h.places p hp v
  exact ⟨h₁,exchange d b t U sys q p v hp hc h₂,h₃⟩

/-- A witness common to the neutral and reduced-depth calls and
all cost estimates. No conclusion for other calibrated plans is needed. -/
def selected : Prop :=
  ∃ (t : Option S → ℝ) (U : ℝ) (sys : WindowPrice.System E) (q : ∀ G : ℕ, Plan d G),
    gaps d b 0 t ∧ high d b t U ∧ calibrated d b U sys q ∧
    neutralAt d b t U sys q ∧ bothDepths d b t U sys q ∧ CheckPlan d b t U sys q

theorem graphSelected (hs : support d b) (hd : determinantSum d b) (h : selected d b) :
    graphRR d b := by
  obtain ⟨t,U,sys,q,_,_,hc,hn,hr,hcst⟩ := h
  exact cancel d b t U sys q hs hd hc
    (removeGuard d b t U sys q hc (simultaneous d b t U sys q hn hr))
    (checked d b t U sys q hc hcst)

/-- The stronger, uniform route still available under the earlier
quantifiers. The cap threshold may depend on t. -/
def attachmentBounds : Prop :=
  ∃ D : ℝ, ∀ t : Option S → ℝ, gaps d b D t →
    ∃ U₀ : ℝ, ∀ U : ℝ, U₀ < U → high d b t U →
    ∀ (sys : WindowPrice.System E) (q : ∀ G : ℕ, Plan d G),
      calibrated d b U sys q → CheckPlan d b t U sys q

theorem graphUniform (hc : calibration74) (hn : neutral88) (hr : calls89)
    (hi : Imaginary E) (hxy : Nonrational x y) (hn0 : 0 < n) (he : Even n)
    (hd : d.Regular) (hb : inputs d b)
    (hdet : determinantSum d b) (hplan : attachmentBounds d b) :
    graphRR d b := by
  apply graphAt d b hc hn hr hi hxy hn0 he hd hb hdet
  obtain ⟨D,h⟩ := hplan
  refine ⟨D,fun t ht => ?_⟩
  obtain ⟨U₀,g⟩ := h t ht
  exact ⟨U₀,fun U hu hcap sys q ha =>
    checked d b t U sys q ha (g U hu hcap sys q ha)⟩

end
end Erdos366.Skeleton.Neutral
