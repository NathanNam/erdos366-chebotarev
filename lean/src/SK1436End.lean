import SK1435End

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


open Finset Erdos366.Chain
theorem head1436 {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun t => head758 (f t)) (𝓝[>] 0) (𝓝 (head758 a)) :=
  (hf.mul ((hf.log ha.ne').sub_const _)).div_const _

theorem tax1436 {ι : Type} [Fintype ι] [DecidableEq ι]
    (w : Link Unit ι) (p q : ℝ → ι → ℝ) (p₀ q₀ : ι → ℝ)
    (h₁ : ∀ i, 0 < p₀ i) (h₂ : ∀ i, 0 < q₀ i)
    (hp : ∀ i, Tendsto (fun t => p t i) (𝓝[>] 0) (𝓝 (p₀ i)))
    (hq : ∀ i, Tendsto (fun t => q t i) (𝓝[>] 0) (𝓝 (q₀ i))) :
    Tendsto (fun t => tax807 (p t) (q t) w) (𝓝[>] 0) (𝓝 (tax807 p₀ q₀ w)) := by
  unfold tax807
  exact (tendsto_finsetSum univ fun i _ =>
    (head1436 (h₁ i) (hp i)).sub (head1436 (h₂ i) (hq i))).sub
    (tendsto_finsetSum univ fun i _ => ((hp i).mul_const _).add ((hq i).mul_const _))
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

include hα hβ in
theorem price1436 {κ : ℝ} (hk : 0 < κ) :
    Tendsto (fun t => quote1435 T Q (moving t) x y hx hy hl hr b v κ)
      (𝓝[>] 0) (𝓝 (price510 T A κ v (φ v))) := by
  rw [← price1434 T Q x y hx hy hl hr b v κ]
  unfold quote1435
  apply Tendsto.const_mul
  apply Tendsto.const_add
  apply tax1436
  · exact fun i => div_pos hk (I₀ _).pos
  · exact fun i => div_pos hk (I₀ _).hi_pos
  · exact fun i => tendsto_const_nhds.div
      (shrink909 (hα (mk₀ i)) (hβ (mk₀ i)) (I₀ (mk₀ i))).1 (I₀ _).pos.ne'
  · exact fun i => tendsto_const_nhds.div
      (shrink909 (hα (mk₀ i)) (hβ (mk₀ i)) (I₀ (mk₀ i))).2.1 (I₀ _).hi_pos.ne'


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.head1436
#print axioms Erdos366.Skeleton.Neutral.tax1436
#print axioms Erdos366.Skeleton.Neutral.price1436
