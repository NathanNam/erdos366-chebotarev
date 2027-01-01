import SK174End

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

/-- Keep the trial-level product formula on the very Gauss system
which produces both sets of prices. This is an additional restriction
on the witnesses in Calibration.paired. -/
def validPaired (sys : WindowPrice.System E) : Prop :=
  ∃ (U : Gauss.System (algebraMap E (AlgebraicClosure E))) (Z : Gauss.Zoom U)
    (v : FinPlace E), U.Valid ∧ Z.WindowProtocol ∧
      Erdos366.PacketCosts.Represents sys (Z.coldLab v) ∧
      sys.W = (Erdos366.PacketCosts.realFrame Z v).W ∧ sys.v₀ = v ∧
      ∀ g : WindowPrice.Factor, (WindowPrice.Pool.frozen Z v g).testPrice.SameTaps sys.C

omit [IsGalois ℚ E] in
theorem forgetValid {sys : WindowPrice.System E} (h : validPaired sys) : paired sys := by
  obtain ⟨U,Z,v,_,hZ⟩ := h
  exact ⟨U,Z,v,hZ⟩

attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

/-- Choose the system before calibration. Retain validity alongside
the zoom protocol, without changing either the cold or the warm price.
This gives no replacement rule for a previously calibrated system. -/
theorem existsValidPaired (K : Type) [Field K] [NumberField K] :
    ∃ sys : WindowPrice.System K, validPaired sys := by
  have := bose
  have := univBose
  have := profiles
  have := Degree.penaltyTheory
  have := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  obtain ⟨U, hu⟩ := Gauss.existence (algebraMap K (AlgebraicClosure K))
  obtain ⟨Z⟩ := Gauss.exists_zoom U
  let v : PPlace K 2 := Classical.ofNonempty
  have hs : Z.WindowProtocol := Z.sheet hu WindowPrice.sensorFormula
  obtain ⟨sys,r,hw,hv,ht⟩ := Erdos366.PacketCosts.from_sheet Z v.val hs
  exact ⟨sys,U,Z,v.val,hu,hs,r,hw,hv,ht⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.validPaired
#print axioms Erdos366.Skeleton.Neutral.forgetValid
#print axioms Erdos366.Skeleton.Neutral.existsValidPaired
