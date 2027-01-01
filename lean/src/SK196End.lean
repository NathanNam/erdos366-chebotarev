import SK196Core
import SK196Valid
import SK181AuxJoint

namespace Erdos366.Skeleton.Neutral
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Prices.Laws
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
local notation "Qbar" => AlgebraicClosure ℚ


open Erdos366.Skeleton.Calibration Erdos366.Skeleton.Depths
open OAI.NumberTheory.Beal.ProbeCalculus
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
open NumberField
attribute [local instance] Erdos366.Columns.library_profiles OAI.NumberTheory.Beal.Cone.costs

/-- The phase comparison and the ordinary window theorem are now
available on one chosen system. The choice of D is arbitrary. -/
theorem shared196 (D : PairData181) (K : Type) [Field K] [NumberField K] :
    let U := system196 D (algebraMap K (AlgebraicClosure K)) (embedding196 K)
    U.Valid ∧ ∃ (Z : Gauss.Zoom U) (v : FinPlace K) (sys : WindowPrice.System K),
    paired sys ∧ validPaired sys ∧ Z.WindowProtocol ∧
    Erdos366.PacketCosts.Represents sys (Z.coldLab v) ∧
    sys.W = (Erdos366.PacketCosts.realFrame Z v).W ∧ sys.v₀ = v ∧
    ∀ g : WindowPrice.Factor, (WindowPrice.Pool.frozen Z v g).testPrice.SameTaps sys.C := by
  have := bose
  have := univBose
  have := profiles
  have := Degree.penaltyTheory
  have := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  let U := system196 D (algebraMap K (AlgebraicClosure K)) (embedding196 K)
  have hu : U.Valid := valid196 (core196 D _ _)
  obtain ⟨Z⟩ := Gauss.exists_zoom U
  let v : PPlace K 2 := Classical.ofNonempty
  have hs : Z.WindowProtocol := Z.sheet hu WindowPrice.sensorFormula
  obtain ⟨sys,r,hw,hv,ht⟩ := Erdos366.PacketCosts.from_sheet Z v.val hs
  have hvp : validPaired sys := ⟨U,Z,v.val,hu,hs,r,hw,hv,ht⟩
  exact ⟨hu,Z,v.val,sys,forgetValid hvp,hvp,hs,r,hw,hv,ht⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.shared196
