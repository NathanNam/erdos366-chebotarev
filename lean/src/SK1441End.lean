import SK1440End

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

include hα hβ in
theorem length1441 (i : Fin T.m) :
    Tendsto (fun t => (((M₀ t).band i).len)) (𝓝[>] 0) (𝓝 (T.band i).len) := by
  by_cases h : i ∈ used1403 T Q
  · obtain ⟨z,rfl⟩ := h
    have he (t : ℝ) := hit1433 T Q (moving t) z
    change Tendsto (fun t => ((M₀ t).band (at₀ z)).len) _ _
    simp only [he]
    obtain ⟨hl,hr,_⟩ := shrink909 (hα z) (hβ z) (I₀ z)
    exact (hr.div hl (I₀ z).pos.ne').log (div_pos (I₀ z).hi_pos (I₀ z).pos).ne'
  have he (t : ℝ) := miss1433 T Q (moving t) h
  simp only [he]
  exact tendsto_const_nhds

include hα hβ in
theorem mass1441 : Tendsto (fun t => stripMass1440 T Q (moving t)) (𝓝[>] 0) (𝓝 0) := by
  have he (i : Fin T.m) := ((length1441 T Q α β hα hβ i).const_sub (T.band i).len).const_mul
    (T.w i).cut.J.mass
  simpa only [sub_self,mul_zero,sum_const_zero] using!
    tendsto_finsetSum univ fun i _ => he i

include hα hβ in
theorem uniform1441 (w : FinPlace K) (c ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ (N : ScaledModel w c) [N.WindowLaws] (u : Factor),
      |reported1162 N T [] a δ u - reported1162 N (M₀ t) [] a δ u| ≤ ε := by
  obtain ⟨I,_⟩ := (env1162 T).typed_exists
  obtain ⟨H,hH,_,_,_,hw⟩ := roof1390 T w c [] a δ I
  have h := (mass1441 T Q α β hα hβ).mul_const H
  rw [zero_mul] at h
  filter_upwards [h.eventually (gt_mem_nhds hε),
    eventually_all.mpr fun i => (shrink909 (hα i) (hβ i) (I₀ i)).2.2] with t he hb
  intro N _ u
  exact (loss1440 T Q (moving t) N a δ u (fun i => (hb i).1) hH hw).trans he.le


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.length1441
#print axioms Erdos366.Skeleton.Neutral.mass1441
#print axioms Erdos366.Skeleton.Neutral.uniform1441
