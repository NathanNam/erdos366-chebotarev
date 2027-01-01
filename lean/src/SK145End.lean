import SK145Cost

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

variable (p : Nat.Primes) (v : PPlace E p.val) (a : Plan d G) (l k : ℕ)
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Cone
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles

/-- One model at one prefix. All five probes use a common quotient
divisible by the longer prefix modulus. No charge comparison is assumed. -/
def probeData (Z : ScaledModel v.val a.κ₀) : Prop :=
  reservePresent d b t U p v a l Z ∧ recoverFirst d b t U p v a l Z ∧
  ∃ (m : ℕ) (_hm : NeZero m), modulus b.pr (l+k) ∣ m ∧
    ∃ r : Parts d p v a Z m,
      twoInputs d b t U p v a l Z m r ∧ topRepresents d b p v a l k Z m r ∧
      lengths d b t p v a l k Z m r

theorem toJoint (Z : ScaledModel v.val a.κ₀) (h : probeData d b t U p v a l k Z) :
    jointReading d b t U p v a l k Z := by
  obtain ⟨hb,⟨D,hd⟩,m,hm,_,r,hi,hr,hl⟩ := h
  exact ⟨withBase d b p v a l Z m (sharedProbe d p v a Z m r),D,
    reserveSupplied d b t U p v a l Z m r hb hi,hd,completion d b t p v a l k Z m r hr hl⟩

variable (sys : WindowPrice.System E) (q : ∀ G : ℕ, Plan d G)

/-- k cannot grow with G. The quotient and probe data may vary with
G, prefix and positive-scale model. -/
def probeTail : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ᶠ G : ℕ in atTop, ∀ l : ℕ, 1 ≤ l → l ≤ G^40 →
    ∀ Z, probeData d b t U p v (q G) l k Z

theorem toAttachments (h : probeTail d b t U p v q) : attachments d b t U q p v := by
  obtain ⟨k,hk,hh⟩ := h
  exact ⟨k,hk,hh.mono fun G hG l hl hu Z =>
    toJoint d b t U p v (q G) l k Z (hG l hl hu Z)⟩

structure ProbePlan : Prop where
  places : ∀ p ∈ b.pr, ∀ v : PPlace E p.val,
    priorEstimate d b sys q p v ∧ probeTail d b t U p v q ∧ coldEstimate d b t U sys q p v
  change : changeAtZero d b t U sys q
  old : oldEstimate d b sys q
  price : priceEstimate d b t U sys q
  fee : feeEstimate d q

theorem toCheck (h : ProbePlan d b t U sys q) : CheckPlan d b t U sys q := by
  refine ⟨?_,h.change,h.old,h.price,h.fee⟩
  intro p hp v
  obtain ⟨h₀,h₁,h₂⟩ := h.places p hp v
  exact ⟨h₀,toAttachments d b t U p v q h₁,h₂⟩

def probeWitness : Prop :=
  ∃ (t : Option S → ℝ) (U : ℝ) (sys : WindowPrice.System E) (q : ∀ G : ℕ, Plan d G),
    gaps d b 0 t ∧ high d b t U ∧ calibrated d b U sys q ∧
    neutralAt d b t U sys q ∧ bothDepths d b t U sys q ∧ ProbePlan d b t U sys q

theorem graphWitness (hs : support d b) (hd : determinantSum d b) (h : probeWitness d b) :
    graphRR d b := by
  obtain ⟨t,U,sys,q,hg,hu,hc,hn,hr,ha⟩ := h
  exact graphSelected d b hs hd ⟨t,U,sys,q,hg,hu,hc,hn,hr,toCheck d b t U sys q ha⟩

def probeBounds : Prop :=
  ∃ D : ℝ, ∀ t : Option S → ℝ, gaps d b D t →
    ∃ U₀ : ℝ, ∀ U : ℝ, U₀ < U → high d b t U →
    ∀ (sys : WindowPrice.System E) (q : ∀ G : ℕ, Plan d G),
      calibrated d b U sys q → ProbePlan d b t U sys q

theorem graphProbes (hc : calibration74) (hn : neutral88) (hr : calls89)
    (hi : Imaginary E) (hxy : Nonrational x y) (hn0 : 0 < n) (he : Even n)
    (hd : d.Regular) (hb : inputs d b)
    (hdet : determinantSum d b) (hplan : probeBounds d b) :
    graphRR d b := by
  apply graphUniform d b hc hn hr hi hxy hn0 he hd hb hdet
  obtain ⟨D,h⟩ := hplan
  refine ⟨D,fun t ht => ?_⟩
  obtain ⟨U₀,g⟩ := h t ht
  exact ⟨U₀,fun U hu hcap sys q ha =>
    toCheck d b t U sys q (g U hu hcap sys q ha)⟩

end
end Erdos366.Skeleton.Neutral
