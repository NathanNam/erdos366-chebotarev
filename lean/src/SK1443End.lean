import SK1442End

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

def movingDefect1443 :=
  let C₀ := M (reported1162 (Z₀.coldLab v₀) C [] a 0)
  let W₀ := fun w : FinPlace K => M (fun u => Z₀.mean w κ fun z =>
    reported1162 (Z₀.thermalLab hk z) C [] a 0 u)
  let F₀ := fun w : InfinitePlace K =>
    M (reported1162 (Z₀.coldLab v₀) C [] a (offset1417 T Q w κ))
  (∑ w ∈ V, w.place.weight * (C₀ - W₀ w)) -
    ∑ w, (Place.inf w).weight * (F₀ w - C₀ + arch1437 T Q B x y hx hy hl hr w κ)

local notation "amt" => (fun U => movingDefect1443 T Q D₀ Z₀ v₀ U x y hx hy hl hr a hk V M)

theorem identify1443 :
    amt B = M (defect1418 C R D₀ Z₀ v₀ a hk V []) := by
  unfold defect1418 movingDefect1443
  simp only [Mean.sub,Mean.add,Mean.sum,Mean.mul,Mean.const,archEq1437]
  rfl

include hα hβ in
theorem limit1443 :
    Tendsto (fun t => amt (moving t)) (𝓝[>] 0) (𝓝 goal₀) := by
  unfold movingDefect1443 defect1418
  simp only [Mean.sub,Mean.add,Mean.sum,Mean.mul,Mean.const]
  have hc := cold1442 T Q D₀ Z₀ v₀ a 0 α β hα hβ M
  refine Tendsto.sub (tendsto_finsetSum V fun w _ => ?_)
    (tendsto_finsetSum univ fun w _ => ?_)
  · exact (hc.sub (warm1442 T Q D₀ Z₀ a α β hα hβ M w hk)).const_mul _
  · exact (((cold1442 T Q D₀ Z₀ v₀ a (offset1417 T Q w κ) α β hα hβ M).sub hc).add
      (archLimit1437 T Q x y hx hy hl hr w α β hα hβ hk)).const_mul _


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.movingDefect1443
#print axioms Erdos366.Skeleton.Neutral.identify1443
#print axioms Erdos366.Skeleton.Neutral.limit1443
