import SK1412End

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


open Finset WindowPrice Profile Gauss ScaledModel
attribute [local instance] Cone.costs Test1162.fx Test1162.nx Tap1162.fy Tap1162.gy
set_option maxHeartbeats 9600000
set_option maxRecDepth 2000
variable {K : Type} [Field K] [NumberField K] {φ : InfinitePlace K → (K →+* ℂ)}
    (T : Test1162 K) (Q : Modes1162 T φ)
    (D₀ : PairData181)
    (Z₀ : Zoom (system196 D₀ (algebraMap K (AlgebraicClosure K)) (embedding196 K))) (v₀ : FinPlace K)

open Sensor
variable {n : ℕ} (k : Fin (n+1))
local notation "D" => labels1392 T Q
local notation "J" => Shell901 D k.val
local notation "Y" => Missing917 D k
local notation "I₀" => interval1392 T Q

variable (g : Factor) {t : ℝ} (ht : 0 < t) (a : ℝ)
local notation "ix" => lookup1405 T Q k
local notation "ρ" => factor1165 I₀ g (k:=Fin.val k)
local notation "ε₀" => edge912 I₀ (reciprocal1406 g) t

local notation "H₀" => page1406 T Q k g a ht
local notation "P₀" => sector1406 T Q k
local notation "B₀" => band1406 T Q k g ht

variable (v : InfinitePlace K)

local notation "pages" => (fun r : Fin (n+1) => page1406 T Q r g a ht)
def chain1413 (bb : Fin Q.k) {δ : ℝ} (hδ : 0 < δ) (he : ∀ r : Fin (n+2), Function.Injective (fun c : Column911 D n => ε₀ c r.val)) : Cascade1162 pages := by
  refine ⟨n+1,Fintype.card (Fin (Q.block bb).m × Shell901 D n),Nat.succ_pos n,positive1412 T Q (n:=n) bb,id,?_,
    (fun r i => cell1405 T Q r (strip1412 T Q (n:=n) bb i)),(Q.block bb).sector,(fun r i => ε₀ (strip1412 T Q (n:=n) bb i) r.val),
    (fun r => (he r).comp (stripInj1412 T Q (n:=n) bb)),?_,
    (fun r w i => center1408 T Q r w (strip1412 T Q (n:=n) bb i)),
    (fun r w => (indexed1411 T Q r g ht a w bb hδ (he r.succ)).choose),?_,?_,?_⟩
  · intro r s h
    change (s.val : ℤ) = (r.val : ℤ) + 1
    omega
  · exact fun r i => legs1407 T Q r g ht a (strip1412 T Q (n:=n) bb i)
  · exact fun r w => (indexed1411 T Q r g ht a w bb hδ (he r.succ)).choose_spec.1
  · exact fun r w => (indexed1411 T Q r g ht a w bb hδ (he r.succ)).choose_spec.2.1
  · exact fun r w => (indexed1411 T Q r g ht a w bb hδ (he r.succ)).choose_spec.2.2.1


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.chain1413
