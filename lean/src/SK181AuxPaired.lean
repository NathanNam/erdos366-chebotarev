import SK181AuxPool
import SK175Valid

/- Signed window prices. Adapted from skel175/SK175Valid.lean and the signed pool.
   All calculations use the original tests and laboratories. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 7600
noncomputable section
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
open WindowPrice

attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

/-- Product formula on the SAME mean and price assignment as validPaired.
Only the accounting changes. No substitution of cold or warm prices is made. -/
theorem pfSigned181 {E : Type} [Field E] [NumberField E]
    {Ω : Type} [Finite Ω] [Nonempty Ω] {A : Env Ω}
    {sys : WindowPrice.System E} (hs : validPaired sys) {κ : ℝ} (hk : 0 < κ)
    {t : Test E A} {F : Finset (FinPlace E)} (hc : t.Covered F) :
    ∑ v ∈ F, v.place.weight * (sys.C.cost t - (sys.W v κ).cost t) ≤
      sys.C.cost (t.discount181 κ) - sys.C.cost t + κ * t.fee181 := by
  obtain ⟨U,Z,v,hu,h,r,hw,_,_⟩ := hs
  have := bose
  have := univBose
  have := Degree.penaltyTheory
  have := Algebra.IsAlgebraic.trans ℚ E (AlgebraicClosure E)
  have he : sys.C = (Erdos366.PacketCosts.realFrame Z v).C :=
    TestPrice.ext fun u => r u
  rw [he,hw]
  exact reduce_frame181 (Erdos366.PacketCosts.realFrame Z v)
    (fun _ hl => literal181 Z v h hu sensorFormula hl) t hk hc

end Erdos366.Skeleton.Neutral
end

#print axioms Erdos366.Skeleton.Neutral.pfSigned181
