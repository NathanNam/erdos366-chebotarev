import SK374End
import SK372End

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


open Global366.SlotEnergy.Component
open Global366.GainLink.Packet Global366.GainLink
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Station
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000
variable {M k j : ℕ} {X : ℝ} (T : Slots E M)
local notation "W[" n "," j "]" => fixedBatch T n j
local notation "L[" n "," j "]" => Lowering (Supply T n j) (Move E n j)
local notation "U[" n "," j "," k "]" => Remaining (Supply T n j) (Move E n j) k
open Census Interlace LiftChain

def consecutive375 (r : Option (Move E n j) → ℕ) : Prop :=
  ∀ i m l, r i ≤ r m → r m ≤ r l →
      compact374 T i = compact374 T l → compact374 T i = compact374 T m

omit [IsGalois ℚ E] in
theorem expand375 (he : Even n) (hj : 0 < j) (hk : 0 < k) (hX : 192 ≤ X)
    (A : Short T x y n j) (h : consecutive375 T A.r) :
    ∃ F : (W[n,j]).Layout hk X x y n, expands360 T A F ∧
      ∀ a b d, F.r a < F.r b → F.r b < F.r d →
        key370 T a = key370 T d → key370 T a = key370 T b := by
  let f := mark374 T (n:=n) (j:=j)
  obtain ⟨F,hF,hp⟩ := layout372 T he hj hk hX A (grouped373 A.r f)
    (inj373 _ _) (compact373 _ _ A.unique) (feeds373 _ _) (pair373 _ _)
  refine ⟨F,hF,?_⟩
  rw [hp]
  exact lifted374 T A.r h

omit [IsGalois ℚ E] in
theorem exact375 (he : Even n) (hn : 0 < n) (hj : 0 < j) (hk : 0 < k) (hX : 192 ≤ X)
    (A : Short T x y n j) (h : consecutive375 T A.r) :
    ∃ (F : (W[n,j]).Layout hk X x y n)
      (w : U[n,j,k] → U[n,j,k] → ℕ), expands360 T A F ∧ protects359 T F w ∧ ordered359 T F w := by
  obtain ⟨F,hF,hp⟩ := expand375 T he hj hk hX A h
  obtain ⟨w,hw,ho⟩ := combine370 T he hn hX F hp
  exact ⟨F,w,hF,hw,ho⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.consecutive375
#print axioms Erdos366.Skeleton.Neutral.expand375
#print axioms Erdos366.Skeleton.Neutral.exact375
