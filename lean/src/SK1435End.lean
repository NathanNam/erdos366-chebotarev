import SK1434End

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
local notation "C" => change1433 T Q B
local notation "blk" => block1434 T Q B x y hx hy hl hr
local notation "W" => link1434 T Q x y hx hy hl hr b v

def modes1435 : Modes1162 C φ where
  k := Q.k
  block := fun i => blk i fl fr
  disjoint := Q.disjoint
  r := Q.r
  unchanged := Q.unchanged
  legal := Q.legal

local notation "R" => modes1435 T Q B x y hx hy hl hr fl fr

theorem bands1435 : interval1392 C R = B :=
  funext (hit1433 T Q B)

def quote1435 (κ : ℝ) :=
  let u := fun i => κ / (B (mk₀ i)).lo
  let w := fun i => κ / (B (mk₀ i)).hi
  (A).sector.mass *
    (charge746 W (fun z i => φ v (arg1162 T ((A).col i) z) - (A).μ v i) +
     tax807 u w W)

theorem quoteEq1435 (κ : ℝ) :
    price510 C ((R).block b) κ v (φ v) =
      quote1435 T Q B x y hx hy hl hr b v κ := by
  unfold price510
  simp only
  have he (i : Fin (A).m) : (C).band (((R).block b).col i) = B (mk₀ i) :=
    hit1433 T Q B (mk₀ i)
  have h₁ : (fun i => κ / ((C).band (((R).block b).col i)).lo) =
      (fun i => κ / (B (mk₀ i)).lo) := by
    funext i
    erw [he i]
  have h₂ : (fun i => κ / ((C).band (((R).block b).col i)).hi) =
      (fun i => κ / (B (mk₀ i)).hi) := by
    funext i
    erw [he i]
  erw [h₁,h₂]
  rfl


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.modes1435
#print axioms Erdos366.Skeleton.Neutral.bands1435
#print axioms Erdos366.Skeleton.Neutral.quote1435
#print axioms Erdos366.Skeleton.Neutral.quoteEq1435
