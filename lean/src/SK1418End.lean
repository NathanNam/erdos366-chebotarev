import SK1417End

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
local notation "ε₀" => edge912 I₀ (reciprocal1406 g) t

local notation "H₀" => page1406 T Q k g a ht
local notation "P₀" => sector1406 T Q k
local notation "B₀" => band1406 T Q k g ht

variable (v : InfinitePlace K)

variable (b : Fin Q.k)
local notation "I₁" => Fin (Block1162.m (Q.block b))
local notation "C₀" => I₁ × Shell901 D n

local notation "embed" => (@Sigma.mk (Fin (Modes1162.k Q)) (fun r => Fin (Block1162.m (Modes1162.block Q r))) b)
local notation "path" => promote1409 T Q (n:=n) b
local notation "lo" => (fun c : C₀ => ε₀ (path c) k.val)
local notation "hi" => (fun c : C₀ => ε₀ (path c) (k.val+1))
local notation "ω" => Sector.mass (Block1162.sector (Q.block b))
local notation "costL" => (fun c : C₀ => ω / lo c)
local notation "costR" => (fun c : C₀ => ω / hi c)
local notation "xs" => (fun (x : J → T.X) (c : C₀) => signals1408 T Q k g ht a v x (path c))

local notation "ord" => order1411 T Q (n:=n) b
local notation "cols" => Fin (Fintype.card C₀)
local notation "at₀" => strip1412 T Q (n:=n) b
local notation "pages" => (fun r : Fin (n+1) => page1406 T Q r g a ht)
variable {κ : ℝ} (hk : 0 < κ)
  (hi₀ : apart1414 T Q (n:=n) g t)


local notation "A₀" => partition1414 T Q g ht a hk hi₀
local notation "C₁" => Partition1162.c (A₀)
variable (V : Finset (FinPlace K))

def defect1418 (X : List (Exact1162 T)) (u : Factor) :=
  let C := reported1162 (Z₀.coldLab v₀) T X a 0 u
  let W := fun w : FinPlace K => Z₀.mean w κ fun z =>
    reported1162 (Z₀.thermalLab hk z) T X a 0 u
  let C' := fun w : InfinitePlace K => reported1162 (Z₀.coldLab v₀) T X a (offset1417 T Q w κ) u
  (∑ w ∈ V, w.place.weight * (C - W w)) -
    ∑ w, (Place.inf w).weight * (C' w - C + arch510 T Q κ w)

include ht hi₀ in
theorem finite1418 (hG : IsGalois ℚ K) (hT : IsTotallyComplex K)
    (S : Set ℝ) (hS : S.Countable) (hd : Dense S)
    (hA : allowed1162 S T)
    (hx : ∀ i x w, 1 < (w : FinPlace K).abv (arg1162 T i x) → w ∈ V)
    (hφ : ∀ w, InfinitePlace.mk (φ w) = w) :
    let C := reported1162 (Z₀.coldLab v₀) T [] a 0
    let W := fun (w : FinPlace K) u => Z₀.mean w κ fun z =>
      reported1162 (Z₀.thermalLab hk z) T [] a 0 u
    let C' := fun (w : InfinitePlace K) =>
      reported1162 (Z₀.coldLab v₀) T [] a (offset1417 T Q w κ)
    (∑ r : Fin (n+1), ∑ w ∈ V, w.place.weight *
      (layer1417 T Q r g C - layer1417 T Q r g (W w))) ≤
      ∑ w, (Place.inf w).weight *
        ((∑ r : Fin (n+1), (layer1417 T Q r g (C' w) - layer1417 T Q r g C)) +
        ((∑ r : Fin (n+1), layer1417 T Q r g (fun _ => arch510 T Q κ w)) +
          κ * extra1416 T Q (n:=n) g (t:=t))) := by
  have hp := pointwise1389 D₀ Z₀ v₀ hG hT S hS hd κ hk V (n+1)
    pages (fun r => allowed1406 T Q r g ht a S hA)
    (fun r => support1406 T Q r g ht a V hx) φ hφ A₀ 0
  refine le_trans ?_ (le_trans hp ?_)
  · refine sum_le_sum fun r _ => sum_le_sum fun w _ => le_of_eq ?_
    exact congrArg₂ (fun x y => w.place.weight * (x - y))
      (value1417 T Q r g ht a (Z₀.coldLab v₀)).symm
      (warm1417 T Q D₀ Z₀ r g ht a hk w).symm
  · refine sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
      (add_le_add (sum_le_sum fun r _ => le_of_eq ?_) (arch1416 T Q g ht a w hk hi₀))
      (Place.inf w).weight_pos.le
    exact congrArg₂ (· - ·) (shift1417 T Q D₀ Z₀ v₀ r g ht a w hk hi₀)
      (value1417 T Q r g ht a (Z₀.coldLab v₀))


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.defect1418
#print axioms Erdos366.Skeleton.Neutral.finite1418
