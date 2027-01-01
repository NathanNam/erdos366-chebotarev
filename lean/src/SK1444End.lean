import SK1443End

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

variable (a : ℝ) {κ : ℝ} (hk : 0 < κ) (V : Finset (FinPlace K)) (M : Mean Factor)
local notation "M₀" => (fun t => change1433 T Q (moving t))
local notation "goal₀" => M (defect1418 T Q D₀ Z₀ v₀ a hk V [])



def movingFee1444 (n : ℕ) :=
  |κ * (((1 - Real.eulerMascheroniConstant)/2 *
    ∑ i : D, (Q.block i.1).sector.mass / (B i).hi) * shellMass901 B n)|

theorem feeEq1444 (n : ℕ) :
    |κ * (terminal1419 C R * shellMass901 (interval1392 C R) n)| =
      movingFee1444 T Q B (κ:=κ) n := by
  unfold terminal1419
  erw [bands1435 T Q B x y hx hy hl hr fl fr]
  rfl

include hα hβ in
theorem scale1444 (z : D → ℕ) :
    Tendsto (fun t => (scale901 (moving t) z).val) (𝓝[>] 0)
      (𝓝 (scale901 I₀ z).val) := by
  unfold scale901
  refine tendsto_finsetProd univ fun i _ => ?_
  obtain ⟨lo₀,hi₀,_⟩ := shrink909 (hα i) (hβ i) (I₀ i)
  exact (lo₀.div hi₀ (I₀ i).hi_pos.ne').pow (z i)

include hα hβ in
theorem feeLimit1444 (n : ℕ) :
    Tendsto (fun t => movingFee1444 T Q (moving t) (κ:=κ) n)
      (𝓝[>] 0) (𝓝 |κ * (terminal1419 T Q * shellMass901 I₀ n)|) := by
  unfold movingFee1444 terminal1419 shellMass901
  apply Tendsto.abs
  apply Tendsto.const_mul
  refine Tendsto.mul (Tendsto.const_mul _ (tendsto_finsetSum univ fun i _ => ?_))
    (tendsto_finsetSum univ fun z _ => scale1444 T Q α β hα hβ z.val)
  exact tendsto_const_nhds.div (shrink909 (hα i) (hβ i) (I₀ i)).2.1 (I₀ i).hi_pos.ne'


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.movingFee1444
#print axioms Erdos366.Skeleton.Neutral.feeEq1444
#print axioms Erdos366.Skeleton.Neutral.scale1444
#print axioms Erdos366.Skeleton.Neutral.feeLimit1444
