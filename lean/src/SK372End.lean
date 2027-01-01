import SK372Every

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

open Census Census.Pivot Interlace LiftChain

omit [IsGalois ℚ E] in
theorem layout372 (he : Even n) (hj : 0 < j) (hk : 0 < k) (hX : 192 ≤ X)
    (A : Short T x y n j)
    (R : Option L[n,j] → ℕ) (hR : Function.Injective R)
    (hc : ∀ i l : Option (Move E n j),
      R (i.map Sum.inr) < R (l.map Sum.inr) → A.r i < A.r l)
    (hbelow : ∀ (a : Option (Move E n j)) i w,
      R (a.map Sum.inr) < R (some (.inl (i,w))))
    (hpair : ∀ i, R (some (.inl (i,true))) < R (some (.inl (i,false)))) :
    ∃ F : (W[n,j]).Layout hk X x y n, expands360 T A F ∧ F.r = flex371 k R := by
  let W := W[n,j]
  have h := equal_counts T he hj k
  have all (g : Aut E) (u : ℝ) (hu : 0 < u) :=
    every372 R hR hc A.det hbelow hpair (A.grades g u hu)
      (q:=fun i => (W.sheet hk).sourceOrders X i g u)
      (o:=finalOrders (W.scalar k X) n g u)
      (h hk X hX g ⟨u,hu⟩) (fun v _ => on_batch T hk hX g u v n j)
  refine ⟨⟨expand k A.old,flex371 k R,injective371 R k,A.c,A.d,A.det,?_,?_⟩,⟨rfl,rfl,rfl⟩,rfl⟩
  · exact fun g u hu => (all g u hu).1
  · exact fun g u hu => (all g u hu).2

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.layout372
