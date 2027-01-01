import SK1436End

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
variable (α β : labels1392 T Q → ℝ) (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
local notation "moving" => motion1432 I₀ α β

local notation "R" => modes1435 T Q B x y hx hy hl hr fl fr

def arch1437 (κ : ℝ) :=
    κ * (∑ i, ungrouped1403 T (φ v) (used1403 T Q) Q.r i) +
      ∑ j, quote1435 T Q B x y hx hy hl hr j v κ

theorem archEq1437 (κ : ℝ) :
    arch510 C R κ v = arch1437 T Q B x y hx hy hl hr v κ := by
  rw [cost1416]
  refine congrArg₂ (· + ·) (congrArg (κ * ·) ?_) ?_
  · refine sum_congr rfl fun i _ => ?_
    change ungrouped1403 C (φ v) (used1403 T Q) Q.r i =
      ungrouped1403 T (φ v) (used1403 T Q) Q.r i
    unfold ungrouped1403
    by_cases h : i ∈ used1403 T Q
    · erw [ite_eq_left h,ite_eq_left h]
    erw [ite_eq_right h,ite_eq_right h]
    cases Q.r i with
    | none =>
      unfold modeM1162
      erw [miss1433 T Q B h]
      rfl
    | some w =>
      erw [miss1433 T Q B h]
      rfl
  · exact sum_congr rfl fun j _ => quoteEq1435 T Q B x y hx hy hl hr j v fl fr κ

include hα hβ in
theorem archLimit1437 {κ : ℝ} (hk : 0 < κ) :
    Tendsto (fun t => arch1437 T Q (moving t) x y hx hy hl hr v κ)
      (𝓝[>] 0) (𝓝 (arch510 T Q κ v)) := by
  rw [cost1416]
  unfold arch1437
  exact Tendsto.const_add _ (tendsto_finsetSum univ fun j _ =>
    price1436 T Q x y hx hy hl hr j v α β hα hβ hk)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.arch1437
#print axioms Erdos366.Skeleton.Neutral.archEq1437
#print axioms Erdos366.Skeleton.Neutral.archLimit1437
