import SK1407End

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
set_option maxRecDepth 78000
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
local notation "edge" => edge912 I₀ (reciprocal1406 g) t

local notation "H₀" => page1406 T Q k g a ht
local notation "P₀" => sector1406 T Q k
local notation "B₀" => band1406 T Q k g ht

variable (v : InfinitePlace K)

def center1408 (c : Column911 D n) : ℂ :=
  ((divide917 k).symm c).elim (fun _ => 0)
    (fun z => (Q.block z.2.1).μ v z.2.2)

def signals1408 (x : J → T.X) (c : Column911 D n) : ℂ :=
  φ v (arg1162 H₀ (cell1405 T Q k c) x) - center1408 T Q k v c

theorem active1408 (x : J → T.X) (z : J) (i : D) :
    signals1408 T Q k g ht a v x (column917 k z i) =
      φ v (arg1162 T (letter1405 T Q i) (x z)) - (Q.block i.1).μ v i.2 := by
  have h : (divide917 k).symm (column917 k z i) = .inr (z,i) :=
    (divide917 k).symm_apply_apply (.inr (z,i))
  rw [signals1408,center1408,cell1405,h,address1405]
  exact congrArg (fun y => φ v y - (Q.block i.1).μ v i.2)
    (argument1401 T ix ρ k.val a P₀ B₀ z (letter1405 T Q i) x)

theorem silent1408 (x : J → T.X) (y : Y) :
    signals1408 T Q k g ht a v x y.val = 0 := by
  have h : (divide917 k).symm y.val = .inl y := (divide917 k).symm_apply_apply (.inl y)
  have hw : (H₀).w ((ix).symm (.inr y)) = window1392 («J»:=J) T P₀ (.inr y) := by
    change window1392 T P₀ (ix ((ix).symm (.inr y))) = _
    rw [Equiv.apply_symm_apply]
  rw [signals1408,center1408,cell1405,h,address1405]
  unfold arg1162
  erw [hw]
  simp [window1392,Win.marker]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.center1408
#print axioms Erdos366.Skeleton.Neutral.signals1408
#print axioms Erdos366.Skeleton.Neutral.active1408
#print axioms Erdos366.Skeleton.Neutral.silent1408
