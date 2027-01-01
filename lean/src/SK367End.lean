import SK367Orbit
import SK367Roots
import SK364End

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

def key367 (a : Option U[n,j,k]) : Option (Set L[n,j]) :=
  a.map (fun i => orbitSet367 T i.1)

omit [IsGalois ℚ E] in
theorem group367 (a d : U[n,j,k]) (h : allowed357 T a d) :
    key367 T (some a) = key367 T (some d) := by
  obtain ⟨p,rfl⟩ := h
  exact congrArg some (closed367 T a.1 p)

omit [IsGalois ℚ E] in
theorem actual367 {hk : 0 < k} (hX : 192 ≤ X)
    (F : Batch.Layout W[n,j] hk X x y n)
    (v : U[n,j,k] → U[n,j,k] → ℕ) (hv : protects359 T F v)
    (C : Option U[n,j,k] → ℕ)
    (he : ∀ i l, C i = C l ↔ key367 T i = key367 T l)
    (hco : ∀ i l, C i < C l → F.r i < F.r l) :
    ordered359 T F v := by
  refine ranked364 T F v hv C (lineScore367 T) ?_ ?_ hco ?_
  · intro i hi
    have hx : none = some (orbitSet367 T i.1) := (he none (some i)).mp hi
    cases hx
  · intro i l hi
    exact (he _ _).mpr (group367 T i l hi)
  · intro a d h hle p u _
    have eq : orbitSet367 T a.1 = orbitSet367 T d.1 := Option.some.inj ((he _ _).mp h)
    have hd := mem367 T d.1
    rw [← eq] at hd
    obtain ⟨e,he',he''⟩ := hd
    exact orbit367 T a d e he' he'' hle hX p u

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.key367
#print axioms Erdos366.Skeleton.Neutral.group367
#print axioms Erdos366.Skeleton.Neutral.actual367
