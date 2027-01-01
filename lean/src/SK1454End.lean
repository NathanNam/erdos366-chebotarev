import SK1453End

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

open SectorTap Asymptotic
variable {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) (a : ℝ) (g : Factor)
    (y : Exact1162 T) (m : ℕ) [NeZero m]

variable (X : List (Exact1162 T)) (δ : Fin T.m → ℝ)

local notation "F₀" => append1452 T m X
local notation "Q₀" => inherit1452 T Q m X

variable (M : Mean Factor)
local notation "alts" => (fun r : ℕ => append1452 T (r+1) X)

theorem uniform1454 (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ (u : Factor) (w : FinPlace K)
      (c : ℝ) (N : ScaledModel w c) [N.WindowLaws] (η : Fin T.m → ℝ),
      |reported1162 N (alts r) [] a η u - reported1162 N T X a η u| ≤ ε := by
  have hp : 0 < (X.length:ℝ)+1 := by positivity
  filter_upwards [(tendsto_add_atTop_nat 1).eventually
    (report1453 T a X (ε / (X.length+1)) (div_pos he hp))] with r h
  intro u w c N _ η
  apply (h u w c N η).trans
  exact (mul_le_mul_of_nonneg_right (show (X.length:ℝ) ≤ X.length+1 by linarith)
    (div_pos he hp).le).trans_eq (mul_div_cancel₀ _ hp.ne')
theorem cold1454 :
    Tendsto (fun r => M (reported1162 (Z₀.coldLab v₀) (alts r) [] a δ))
      (atTop) (𝓝 (M (reported1162 (Z₀.coldLab v₀) T X a δ))) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [uniform1454 T a X (ε/2) (half_pos he)] with r h
  rw [Real.dist_eq,← Mean.sub]
  exact (M.abs_le (fun u => h u v₀ 0 (Z₀.coldLab v₀) δ)).trans_lt (half_lt_self he)

theorem warm1454 (w : FinPlace K) (hk : 0 < κ) :
    Tendsto (fun r => M (fun u => Z₀.mean w κ (fun z =>
      reported1162 (Z₀.thermalLab hk z) (alts r) [] a 0 u)))
      (atTop) (𝓝 (M (fun u => Z₀.mean w κ (fun z =>
        reported1162 (Z₀.thermalLab hk z) T X a 0 u)))) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [uniform1454 T a X (ε/2) (half_pos he)] with r h
  rw [Real.dist_eq,← Mean.sub]
  refine lt_of_le_of_lt (M.abs_le ?_) (half_lt_self he)
  intro u
  rw [← Mean.sub]
  exact (Z₀.mean w κ).abs_le fun z => h u w κ (Z₀.thermalLab hk z) 0


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.uniform1454
#print axioms Erdos366.Skeleton.Neutral.cold1454
#print axioms Erdos366.Skeleton.Neutral.warm1454
