import SK1441End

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

open Asymptotic
variable {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
    (a : ℝ) (δ : Fin T.m → ℝ) (g : Factor)
local notation "C" => change1433 T Q B
variable (α β : labels1392 T Q → ℝ) (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
local notation "moving" => motion1432 I₀ α β

local notation "M₀" => (fun t => change1433 T Q (moving t))

variable (M : Mean Factor)

include hα hβ in
theorem cold1442 :
    Tendsto (fun t => M (reported1162 (Z₀.coldLab v₀) (M₀ t) [] a δ))
      (𝓝[>] 0) (𝓝 (M (reported1162 (Z₀.coldLab v₀) T [] a δ))) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [uniform1441 T Q a δ α β hα hβ v₀ 0 (ε/2) (half_pos he)] with t h
  rw [dist_comm,Real.dist_eq,← Mean.sub]
  exact (M.abs_le (fun u => h (Z₀.coldLab v₀) u)).trans_lt (half_lt_self he)

include hα hβ in
theorem warm1442 (w : FinPlace K) (hk : 0 < κ) :
    Tendsto (fun t => M (fun u => Z₀.mean w κ (fun z =>
      reported1162 (Z₀.thermalLab hk z) (M₀ t) [] a 0 u)))
      (𝓝[>] 0) (𝓝 (M (fun u => Z₀.mean w κ (fun z =>
        reported1162 (Z₀.thermalLab hk z) T [] a 0 u)))) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [uniform1441 T Q a 0 α β hα hβ w κ (ε/2) (half_pos he)] with t h
  rw [dist_comm,Real.dist_eq,← Mean.sub]
  refine lt_of_le_of_lt (M.abs_le ?_) (half_lt_self he)
  intro u
  rw [← Mean.sub]
  exact (Z₀.mean w κ).abs_le fun z => h (Z₀.thermalLab hk z) u


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cold1442
#print axioms Erdos366.Skeleton.Neutral.warm1442
