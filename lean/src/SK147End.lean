import SK147Supply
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
variable (Z : ScaledModel v.val a.κ₀) (m : ℕ) [NeZero m]

theorem supplyIff (hp : p ∈ b.pr) (hd : modulus b.pr (l+k) ∣ m)
    (J : Places d a → TupleProbe d p v a Z m) :
    twoInputs d b t U p v a l Z m
      (actualParts d b U p v a l k Z m hp hd (rowParts d b t U p v a Z m J)) ↔
    jetInput d b t U p v a l Z m J := by
  refine ⟨?_,bothInputs d b t U p v a l k Z m J hp hd⟩
  intro h q
  refine Read.le_iff.mpr fun W u hu => ?_
  have hs := (World.sees_read (.of_forall fun _ => xTyped d a m q)).mp
    (hu.mono (h q).1)
  exact (World.sees_read (.of_forall fun _ => xTyped d a m q)).mpr
    ⟨hu.assigns,(World.has_sup.mp hs.2).2⟩

def rowData (hp : p ∈ b.pr) : Prop :=
  ∃ (m : ℕ) (_hm : NeZero m) (hd : modulus b.pr (l+k) ∣ m)
    (J : Places d a → TupleProbe d p v a Z m),
    jetInput d b t U p v a l Z m J ∧
    meetLower d b t U p v a l k Z m hp hd (rowParts d b t U p v a Z m J)

theorem toPortData (hp : p ∈ b.pr) (h : rowData d b t U p v a l k Z hp) :
    portData d b t U p v a l k Z hp := by
  obtain ⟨m₀,hne,hd,J,hj,hlo⟩ := h
  exact ⟨spareBase d b t U p v a l Z,firstFromRows d b t U p v a l Z,
    m₀,hne,hd,rowParts d b t U p v a Z m₀ J,
    (supplyIff d b t U p v a l k Z m₀ hp hd J).mpr hj,hlo⟩

variable (sys : WindowPrice.System E) (q : ∀ G : ℕ, Plan d G)

def rowTail (hp : p ∈ b.pr) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ᶠ G : ℕ in atTop, ∀ l : ℕ, 1 ≤ l → l ≤ G^40 →
    ∀ Z, rowData d b t U p v (q G) l k Z hp

theorem toPortTail (hp : p ∈ b.pr) (h : rowTail d b t U p v q hp) :
    portTail d b t U p v q hp := by
  obtain ⟨k,hk,he⟩ := h
  exact ⟨k,hk,he.mono fun K hK l hl hu Z => toPortData d b t U p v (q K) l k Z hp (hK l hl hu Z)⟩

structure RowPlan : Prop where
  places : ∀ p, ∀ hp : p ∈ b.pr, ∀ v : PPlace E p.val,
    priorEstimate d b sys q p v ∧ rowTail d b t U p v q hp ∧ coldEstimate d b t U sys q p v
  change : changeAtZero d b t U sys q
  old : oldEstimate d b sys q
  price : priceEstimate d b t U sys q
  fee : feeEstimate d q

theorem toPortPlan (h : RowPlan d b t U sys q) : PortPlan d b t U sys q := by
  refine ⟨?_,h.change,h.old,h.price,h.fee⟩
  intro p hp v
  obtain ⟨h₀,h₁,h₂⟩ := h.places p hp v
  exact ⟨h₀,toPortTail d b t U p v q hp h₁,h₂⟩

def rowWitness : Prop :=
  ∃ (t : Option S → ℝ) (U : ℝ) (sys : WindowPrice.System E) (q : ∀ G : ℕ, Plan d G),
    gaps d b 0 t ∧ high d b t U ∧ calibrated d b U sys q ∧
    neutralAt d b t U sys q ∧ bothDepths d b t U sys q ∧ RowPlan d b t U sys q

theorem graphRowsSelected (hs : support d b) (hd : determinantSum d b) (h : rowWitness d b) :
    graphRR d b := by
  obtain ⟨t,U,sys,q,hg,hu,hc,hn,hr,ha⟩ := h
  exact graphPortsSelected d b hs hd ⟨t,U,sys,q,hg,hu,hc,hn,hr,toPortPlan d b t U sys q ha⟩

def rowBounds : Prop :=
  ∃ D : ℝ, ∀ t : Option S → ℝ, gaps d b D t →
    ∃ U₀ : ℝ, ∀ U : ℝ, U₀ < U → high d b t U →
    ∀ (sys : WindowPrice.System E) (q : ∀ G : ℕ, Plan d G),
      calibrated d b U sys q → RowPlan d b t U sys q

theorem graphRows (hc : calibration74) (hn : neutral88) (hr : calls89)
    (hi : Imaginary E) (hxy : Nonrational x y) (hn0 : 0 < n) (he : Even n)
    (hd : d.Regular) (hb : inputs d b)
    (hdet : determinantSum d b) (hplan : rowBounds d b) :
    graphRR d b := by
  apply graphPorts d b hc hn hr hi hxy hn0 he hd hb hdet
  obtain ⟨D,h⟩ := hplan
  refine ⟨D,fun t ht => ?_⟩
  obtain ⟨U₀,g⟩ := h t ht
  exact ⟨U₀,fun U hu hcap sys q ha =>
    toPortPlan d b t U sys q (g U hu hcap sys q ha)⟩

end
end Erdos366.Skeleton.Neutral
