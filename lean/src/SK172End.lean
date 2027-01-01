import SK172Actual
import SK172Limit
import SK172Transfer
import SK169End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
variable (p : Nat.Primes) (v : PPlace E p.val) (a : Plan d G)
variable (Z : ScaledModel v.val a.κ₀) (M : ℕ) [NeZero M]
variable (F : JetRange (G := G) d p v M)

open Global366.RealLocal

/-- A common tail for the finite set of letter and leaf pairs.
The packet cost is computed at the actual sector masses. -/
theorem weightedMarkerCost (sys : WindowPrice.System E) (q : ∀ g : ℕ, Plan d g)
    (h : geometry d q) :
    ∀ᶠ g in atTop, (∑ i : ↥d.positiveMass, ∑ l : L,
      (((q g).tag l).mass / (q g).out.mass) *
        (fullContactAt (d.mesh.z 0) d.mesh.M v (SlotEnergy.indicator d.marked i.val l) /
          share d l)) ≤ markerSaving d p v (q g) sys := by
  filter_upwards [Filter.eventually_all.mpr (fun i =>
    Filter.eventually_all.mpr (fun l => actualLeaf d p v q i l h)),
    eventually_gt_atTop 0] with g hg hg'
  refine markerTransfer d p v (q g) sys hg' fun W α i => ?_
  exact sumLeafCost d p v (q g) W α i _ (fun b l => hg i l W α b)

/-- Uniform, before taking the mean, for the reduced bill itself.
The place, calibration and error tolerance precede the scale threshold. -/
theorem uniformPrior (b : Stage d) (U : ℝ) (sys : WindowPrice.System E)
    (q : ∀ g : ℕ, Plan d g) (hp : p ∈ b.pr) (h : calibrated d b U sys q)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ g : ℕ in atTop, ∀ l : ℕ, l ≤ g^40 →
      leafHere d p v + rTotal d * ((l:ℝ) * Real.log p.val) ≤
        priorBill d b (q g) sys p v l + ε := by
  have he : 0 < ε/2 := by positivity
  have hgeo : geometry d q := h.2.1.1
  have lim := weightedLeaves d p v q hgeo
  filter_upwards [weightedMarkerCost d p v sys q hgeo,
    lim.eventually (lt_mem_nhds (sub_lt_self (leafHere d p v) he)),
    calibratedCredit d p v b U sys q hp h, fractionSmall d _ he] with g hw hn hc herr
  have hmark : leafHere d p v - ε/2 ≤ markerSaving d p v (q g) sys := hn.le.trans hw
  intro l hl
  have hbill := hc l hl
  have heq : ∀ m u : ℝ, reducedCapacity d (q g) id ∅ l m u =
      reducedCapacity d (q g) id ∅ 0 m u := by
    intro m u
    simp only [reducedCapacity,modulus,Finset.prod_empty,one_pow]
  dsimp only at hbill
  rw [heq] at hbill
  unfold markerSaving at hmark
  dsimp only at hmark
  linarith only [hmark,hbill,herr]

/-- Spectral 13311–13361 in the registered model. -/
theorem prior : EachStage (@Prior) :=
  priorOfWeighted (fun d p v sys q => weightedMarkerCost d p v sys q)

example : EachStage (@Prior) := prior

/-- Eliminate only the prior estimate from upward7. -/
theorem upward6
    (hc : calibration74) (hn : neutral88) (hr : calls89)
    (hx : EachStage (@Exchange))
    (ho : EachStage (@Old))
    (scan : Erdos366Paper.HypothesisB) :
    Erdos366.Register.s8_5 ∧ SeriesConverges ∧ ImaginaryStableSlack 0.051 ∧
      Erdos366Paper.HypothesisA 0.051 ∧ Erdos366Paper.NoSolution := by
  exact upward7 hc hn hr prior hx ho scan

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.weightedMarkerCost
#print axioms Erdos366.Skeleton.Neutral.uniformPrior
#print axioms Erdos366.Skeleton.Neutral.prior
#print axioms Erdos366.Skeleton.Neutral.upward6
