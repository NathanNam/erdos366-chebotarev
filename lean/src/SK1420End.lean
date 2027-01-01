import SK1419End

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
local notation "gap₀" => defect1418 T Q D₀ Z₀ v₀ a hk V []

theorem layerSum1420 {W : Type} (u : Finset W) (F : W → Factor → ℝ) :
    layer1417 T Q k g (fun x => ∑ w ∈ u, F w x) =
      ∑ w ∈ u, layer1417 T Q k g (F w) := by
  simp only [layer1417,Finset.sum_div]
  rw [sum_comm]

theorem layerMul1420 (p : ℝ) (f : Factor → ℝ) :
    layer1417 T Q k g (fun x => p * f x) = p * layer1417 T Q k g f := by
  simp only [layer1417,mul_sum,mul_div_assoc]

theorem layerSub1420 (f u : Factor → ℝ) :
    layer1417 T Q k g (fun x => f x - u x) =
      layer1417 T Q k g f - layer1417 T Q k g u := by
  simp only [layer1417,sub_div,sum_sub_distrib]

theorem layerAdd1420 (f u : Factor → ℝ) :
    layer1417 T Q k g (fun x => f x + u x) =
      layer1417 T Q k g f + layer1417 T Q k g u := by
  simp only [layer1417,add_div,sum_add_distrib]

include ht hi₀ in
theorem bill1420 (hG : IsGalois ℚ K) (hT : IsTotallyComplex K)
    (S : Set ℝ) (hS : S.Countable) (hd : Dense S)
    (hA : allowed1162 S T)
    (hx : ∀ i x w, 1 < (w : FinPlace K).abv (arg1162 T i x) → w ∈ V)
    (hφ : ∀ w, InfinitePlace.mk (φ w) = w) :
    (∑ r : Fin (n+1), layer1417 T Q r g gap₀) ≤ κ * extra1416 T Q (n:=n) g (t:=t) := by
  have h := finite1418 T Q D₀ Z₀ v₀ g ht a hk hi₀ V hG hT S hS hd hA hx hφ
  unfold defect1418
  simp only [layerSub1420,layerSum1420,layerMul1420,layerAdd1420]
  rw [sum_sub_distrib,sub_le_iff_le_add']
  conv_rhs => lhs; rw [sum_comm]
  refine h.trans ?_
  simp only [← mul_sum,sum_add_distrib]
  simp only [mul_add,sum_add_distrib,← sum_mul,Place.sum_weight_inf,one_mul]
  rw [add_assoc]

theorem unpad1420 (hG : IsGalois ℚ K) (hT : IsTotallyComplex K)
    (S : Set ℝ) (hS : S.Countable) (hd : Dense S)
    (hA : allowed1162 S T)
    (hx : ∀ i x w, 1 < (w : FinPlace K).abv (arg1162 T i x) → w ∈ V)
    (hφ : ∀ w, InfinitePlace.mk (φ w) = w)
    (hs : Function.Injective (fun z : D × Simplex901 D (n+1) =>
      (slot905 I₀ (reciprocal1406 g) z.2.val z.1).lo)) :
    g.val * (∑ r : Fin (n+1), layer1417 T Q r g gap₀) ≤
      κ * (terminal1419 T Q * shellMass901 I₀ n) := by
  apply ge_of_tendsto ((limit1419 T Q g n).const_mul κ)
  filter_upwards [separate913 I₀ (reciprocal1406 g) hs,
    self_mem_nhdsWithin] with x hxI hx₀
  change 0 < x at hx₀
  rw [mul_left_comm κ]
  exact mul_le_mul_of_nonneg_left
    (bill1420 T Q D₀ Z₀ v₀ g hx₀ a hk hxI V hG hT S hS hd hA hx hφ) g.property.le


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.layerSum1420
#print axioms Erdos366.Skeleton.Neutral.layerMul1420
#print axioms Erdos366.Skeleton.Neutral.layerSub1420
#print axioms Erdos366.Skeleton.Neutral.layerAdd1420
#print axioms Erdos366.Skeleton.Neutral.bill1420
#print axioms Erdos366.Skeleton.Neutral.unpad1420
