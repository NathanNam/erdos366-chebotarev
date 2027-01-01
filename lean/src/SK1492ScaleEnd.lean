import SK1492ScaleGeneric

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
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open WindowPrice Erdos366.PacketCosts Finset
open scoped BigOperators
attribute [local instance] Cone.costs
set_option maxHeartbeats 5600000
set_option maxRecDepth 34000
variable {K X : Type} [Field K] [NumberField K] {A : Env X}
  (g : Factor) {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

open Gauss

variable (D₀ : PairData181)
    (Z₀ : Zoom (system196 D₀ (algebraMap K (AlgebraicClosure K)) (embedding196 K)))
    (v₀ : FinPlace K) (sys : WindowPrice.System K)

theorem prices1492 (hs : Z₀.WindowProtocol)
    (hc : Erdos366.PacketCosts.Represents sys (Z₀.coldLab v₀))
    (hw : sys.W = (Erdos366.PacketCosts.realFrame Z₀ v₀).W) :
    stepTwo1492 D₀ Z₀ v₀ sys := by
  intro Y _ _ A₀ t b hb
  constructor
  · rw [hc t]
    change dilation _ = dilation (fun g =>
      reported1162 (Z₀.coldLab v₀) b.T b.taps 0 0 (rev1492 g))
    refine congrArg (fun f : Factor → ℝ => dilation f) ?_
    funext g
    rw [hb (Z₀.coldLab v₀) g]
    exact scAll1492 g (Z₀.coldLab v₀)
      (fun P => (hs P).cold_scale v₀ 0 g.property) t
  intro v κ hk
  rw [hw, W_cost Z₀ v₀ t v hk]
  change dilation _ = dilation (fun g => Z₀.mean v κ fun z =>
    reported1162 (Z₀.thermalLab hk z) b.T b.taps 0 0 (rev1492 g))
  refine congrArg (fun f : Factor → ℝ => dilation f) ?_
  funext g
  change Z₀.mean v κ (fun z => (Pool.scaledWarm Z₀ v hk g z).testPrice.cost t) = _
  refine congrArg (fun f : Z₀.Z v κ → ℝ => Z₀.mean v κ f) ?_
  funext z
  rw [hb (Z₀.thermalLab hk z) g]
  exact scAll1492 g (Z₀.thermalLab hk z)
    (fun P => (hs P).thermal_scale hk z 0 g.property) t

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.prices1492
