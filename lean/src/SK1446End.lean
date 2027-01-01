import SK1445End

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

local notation "I₀" => interval1392 T Q
local notation "at₀" => letter1405 T Q
variable (B : labels1392 T Q → Band)

variable (x y : labels1392 T Q → ℝ) (hx : Function.Injective x) (hy : Function.Injective y)
  (hl : ∀ i j, (interval1392 T Q i).lo < (interval1392 T Q j).lo → x i < x j)
  (hr : ∀ i j, (interval1392 T Q i).hi < (interval1392 T Q j).hi → y i < y j)
variable (b : Fin Q.k) (v : InfinitePlace K)
local notation "mk₀" => (@Sigma.mk (Fin (Modes1162.k Q))
    (fun r => Fin (Block1162.m (Modes1162.block Q r))) b)
local notation "A" => Modes1162.block Q b

variable (fl : ∀ i j, (B i).lo < (B j).lo → x i < x j)
    (fr : ∀ i j, (B i).hi < (B j).hi → y i < y j)
local notation "blk" => block1434 T Q B x y hx hy hl hr
variable (α β : labels1392 T Q → ℝ) (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
local notation "moving" => motion1432 I₀ α β

local notation "R" => modes1435 T Q B x y hx hy hl hr fl fr

variable (a : ℝ) {κ : ℝ} (hk : 0 < κ) (V : Finset (FinPlace K)) (M : Mean Factor)
local notation "M₀" => (fun t => change1433 T Q (moving t))
local notation "goal₀" => M (defect1418 T Q D₀ Z₀ v₀ a hk V [])

variable (hm : ∀ f : Factor → ℝ, Mean.Bdd f → ∀ u : Factor, M (fun z => f (z*u)) = M f)

include hm in
theorem restore1446 (hG : IsGalois ℚ K) (hT : IsTotallyComplex K)
    (S : Set ℝ) (hS : S.Countable) (hd : Dense S)
    (hA : allowed1162 S T)
    (hsup : ∀ i x w, 1 < (w : FinPlace K).abv (arg1162 T i x) → w ∈ V)
    (hφ : ∀ w, InfinitePlace.mk (φ w) = w) (n : ℕ) :
    goal₀ ≤ |κ * (terminal1419 T Q * shellMass901 I₀ n)| := by
  obtain ⟨x₀,y₀,p,q,hx₀,hy₀,hp,hq,hp₀,hq₀,ht⟩ := keys1432 I₀ n
  apply le_of_tendsto_of_tendsto
    (limit1443 T Q D₀ Z₀ v₀ p q hp hq hp₀ hq₀ x₀ y₀ hx₀ hy₀ a hk V M)
    (feeLimit1444 T Q x₀ y₀ hx₀ hy₀ (κ:=κ) n)
  filter_upwards [ht] with t h
  exact compare1445 T Q D₀ Z₀ v₀ (motion1432 I₀ x₀ y₀ t)
    p q hp hq hp₀ hq₀ h.2.2.1 h.2.2.2 a hk V M hm hG hT S hS hd hA hsup hφ h.2.1

include hm in
theorem ordinary1446 (hG : IsGalois ℚ K) (hT : IsTotallyComplex K)
    (S : Set ℝ) (hS : S.Countable) (hd : Dense S)
    (hA : allowed1162 S T)
    (hsup : ∀ i x w, 1 < (w : FinPlace K).abv (arg1162 T i x) → w ∈ V)
    (hφ : ∀ w, InfinitePlace.mk (φ w) = w) :
    let C := M (reported1162 (Z₀.coldLab v₀) T [] a 0)
    let W := fun w : FinPlace K => M (fun u => Z₀.mean w κ fun z =>
      reported1162 (Z₀.thermalLab hk z) T [] a 0 u)
    let C' := fun w : InfinitePlace K => M
      (reported1162 (Z₀.coldLab v₀) T [] a (offset1417 T Q w κ))
    (∑ w ∈ V, w.place.weight * (C - W w)) ≤
      ∑ w, (Place.inf w).weight * (C' w - C + arch510 T Q κ w) := by
  apply result1424 T Q D₀ Z₀ v₀ a hk V M []
  apply ge_of_tendsto (vanish1424 T Q (κ:=κ))
  exact Eventually.of_forall (restore1446 T Q D₀ Z₀ v₀ a hk V M hm hG hT S hS hd hA hsup hφ)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.restore1446
#print axioms Erdos366.Skeleton.Neutral.ordinary1446
