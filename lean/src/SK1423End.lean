import SK1422End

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

variable (M : Mean Factor) (hm : ∀ f : Factor → ℝ, Mean.Bdd f →
    ∀ u : Factor, M (fun y => f (y*u)) = M f)
local notation "gap₀" => defect1418 T Q D₀ Z₀ v₀ a hk V []

def weight1423 (n : ℕ) := ∑ r : Fin (n+1), shellMass901 I₀ r.val

theorem one1423 (n : ℕ) : 1 ≤ weight1423 T Q n := by
  let z : Shell901 D 0 := ⟨0,by simp [degree901]⟩
  have h : 1 ≤ shellMass901 I₀ 0 := by
    calc
      1 = (scale901 I₀ z.val).val := by simp [z,scale901]
      _ ≤ _ := single_le_sum (f:=fun i : Shell901 D 0 => (scale901 I₀ i.val).val)
        (fun i _ => (scale901 I₀ i.val).property.le) (mem_univ z)
  exact h.trans (single_le_sum (f:=fun r : Fin (n+1) => shellMass901 I₀ r.val)
    (fun r _ => sum_nonneg fun i _ => (scale901 I₀ i.val).property.le) (mem_univ 0))

include hm in
theorem averaged1423 (hG : IsGalois ℚ K) (hT : IsTotallyComplex K)
    (S : Set ℝ) (hS : S.Countable) (hd : Dense S)
    (hA : allowed1162 S T)
    (hx : ∀ i x w, 1 < (w : FinPlace K).abv (arg1162 T i x) → w ∈ V)
    (hφ : ∀ w, InfinitePlace.mk (φ w) = w)
    (hs : ∀ u : Factor, Function.Injective (fun z : D × Simplex901 D (n+1) =>
      (slot905 I₀ u z.2.val z.1).lo)) :
    weight1423 T Q n * M gap₀ ≤ κ * (terminal1419 T Q * shellMass901 I₀ n) := by
  exact average1422 T Q M hm gap₀ (bound1422 T Q D₀ Z₀ v₀ a hk V []) n _
    fun u => unpad1420 T Q D₀ Z₀ v₀ u a hk V hG hT S hS hd hA hx hφ (hs _)

include hm in
theorem tail1423 (hG : IsGalois ℚ K) (hT : IsTotallyComplex K)
    (S : Set ℝ) (hS : S.Countable) (hd : Dense S)
    (hA : allowed1162 S T)
    (hx : ∀ i x w, 1 < (w : FinPlace K).abv (arg1162 T i x) → w ∈ V)
    (hφ : ∀ w, InfinitePlace.mk (φ w) = w)
    (hs : ∀ u : Factor, Function.Injective (fun z : D × Simplex901 D (n+1) =>
      (slot905 I₀ u z.2.val z.1).lo)) :
    M gap₀ ≤ |κ * (terminal1419 T Q * shellMass901 I₀ n)| := by
  by_cases hp : 0 ≤ M gap₀
  · exact (le_mul_of_one_le_left hp (one1423 T Q n)).trans
      ((averaged1423 T Q D₀ Z₀ v₀ a hk V M hm hG hT S hS hd hA hx hφ hs).trans
        (le_abs_self _))
  exact (le_of_not_ge hp).trans (abs_nonneg _)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.weight1423
#print axioms Erdos366.Skeleton.Neutral.one1423
#print axioms Erdos366.Skeleton.Neutral.averaged1423
#print axioms Erdos366.Skeleton.Neutral.tail1423
