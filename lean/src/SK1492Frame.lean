import SK1492ScaleEnd
import SK380End
import SK142Separation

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


open WindowPrice Gauss Erdos366.PacketCosts
variable {K : Type} [Field K] [NumberField K]

def frame1492 (sys : WindowPrice.System K) : Prop :=
  ∃ (D : PairData181)
    (Z : Zoom (system196 D (algebraMap K (AlgebraicClosure K)) (embedding196 K)))
    (v : FinPlace K), Z.WindowProtocol ∧ Represents sys (Z.coldLab v) ∧
    sys.W = (realFrame Z v).W ∧ sys.v₀ = v ∧
    ∀ g : WindowPrice.Factor, (WindowPrice.Pool.frozen Z v g).testPrice.SameTaps sys.C

theorem supply1492 (K : Type) [Field K] [NumberField K] :
    ∃ sys : WindowPrice.System K, frame1492 sys ∧ validPaired sys := by
  obtain ⟨D⟩ := pairData181
  obtain ⟨_,Z,v,sys,_,hp,hw,hr,ht⟩ := shared196 D K
  exact ⟨sys,⟨D,Z,v,hw,hr,ht⟩,hp⟩

theorem pair1492 {sys : WindowPrice.System K} (hs : frame1492 sys) : paired sys := by
  obtain ⟨D,Z,v,h⟩ := hs
  exact ⟨_,Z,v,h⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.frame1492
#print axioms Erdos366.Skeleton.Neutral.supply1492
#print axioms Erdos366.Skeleton.Neutral.pair1492
