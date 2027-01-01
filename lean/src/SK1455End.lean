import SK1454End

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

variable (hk : 0 < κ) (V : Finset (FinPlace K))
local notation "altQ" => (fun r : ℕ => inherit1452 T Q (r+1) X)

theorem limit1455 :
    Tendsto (fun r => M (defect1418 (alts r) (altQ r) D₀ Z₀ v₀ a hk V []))
      atTop (𝓝 (M (defect1418 T Q D₀ Z₀ v₀ a hk V X))) := by
  unfold defect1418
  simp only [Mean.sub,Mean.add,Mean.sum,Mean.mul,Mean.const]
  have hc := cold1454 T D₀ Z₀ v₀ a X 0 M
  refine Tendsto.sub (tendsto_finsetSum V fun w _ => ?_)
    (tendsto_finsetSum univ fun w _ => ?_)
  · exact (hc.sub (warm1454 T D₀ Z₀ a X M w hk)).const_mul _
  · exact (((cold1454 T D₀ Z₀ v₀ a X (offset1417 T Q w κ) M).sub hc).add_const
      (arch510 T Q κ w)).const_mul _


theorem all1455 (hm : ∀ f : Factor → ℝ, Mean.Bdd f → ∀ u : Factor, M (fun z => f (z*u)) = M f)
    (hG : IsGalois ℚ K) (hT : IsTotallyComplex K)
    (S : Set ℝ) (hS : S.Countable) (hd : Dense S)
    (hA : allowed1162 S T)
    (hX : ∀ t ∈ X, directions1162 S t.c.I ∧ directions1162 S t.c.J)
    (hsup : ∀ i x w, 1 < (w : FinPlace K).abv (arg1162 T i x) → w ∈ V)
    (hφ : ∀ w, InfinitePlace.mk (φ w) = w) :
    M (defect1418 T Q D₀ Z₀ v₀ a hk V X) ≤ 0 := by
  apply le_of_tendsto (limit1455 T Q D₀ Z₀ v₀ a X M hk V)
  refine Eventually.of_forall fun r => ?_
  unfold defect1418
  simp only [Mean.sub,Mean.add,Mean.sum,Mean.mul,Mean.const]
  exact sub_nonpos.mpr (ordinary1446 (alts r) (altQ r) D₀ Z₀ v₀ a hk V M hm hG hT
    S hS hd (allowed1452 T (r+1) X S hA hX) hsup hφ)

theorem proof510 : spectral510 Z₀ v₀ := by
  intro hG hT S hS hd M hm κ hk V T X hA hX hsup φ hφ Q
  exact Eventually.of_forall fun a =>
    result1424 T Q D₀ Z₀ v₀ a hk V M X
      (all1455 T Q D₀ Z₀ v₀ a X M hk V hm hG hT S hS hd hA hX hsup hφ)

example : spectral510 Z₀ v₀ := proof510 D₀ Z₀ v₀


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.limit1455
#print axioms Erdos366.Skeleton.Neutral.all1455
#print axioms Erdos366.Skeleton.Neutral.proof510
