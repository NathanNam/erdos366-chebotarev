import SK1387End
import SK1284End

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


open Finset WindowPrice Asymptotic ScaledModel Real LocalModel
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose Test1162.fx Test1162.nx Page1181.fx Page1181.nx
set_option maxHeartbeats 11500000
set_option maxRecDepth 68000
variable {K F : Type} [Field K] [NumberField K] [Field F]
    {v : FinPlace K} {κ : ℝ} {n : ℕ} {A : Fin n → Test1162 K}
    {φ : InfinitePlace K → (K →+* ℂ)} (Q : Partition1162 A φ)
    {a : ℝ} (pp : ∀ i, Page1181 (A i) a)
    (P₀ : Finset Nat.Primes) (U : ∀ i, Win K (signal1256 Q i))
    (b : ℕ) (w : P₀ → F) (e : K →+* F)
open Gauss PowerPrice Erdos366.Noise
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators


variable (S c off : ℝ)
open Erdos366.Chain Erdos366.Head Erdos366.Sim

open Degree
attribute [local instance] Roots1292.field Roots1292.nf Roots1292.gal Degree.penaltyTheory
set_option maxHeartbeats 1510000
variable {m : ℕ} (G : ∀ j, Roots1292 K P₀ m j)
  (Y : ∀ j, Rig (G j).F (bundle1279 Q pp P₀ U j) (coords1262 Q))
  (he : ∀ j, (Y j).env = env1276 Q pp U (letters996 P₀ j))
  (hc : ∀ j, (Y j).coeff = array1279 Q pp P₀ U j (G j).w (G j).ι)

attribute [local instance] signChoices1282
open Erdos366.Prices.Cut Erdos366.Prices.LocalCost Erdos366.Prices.Other
variable (hne : Nonempty (Ordinary1178 Q) ∨ Nonempty (Fin Q.k))
variable (W : (K →+* ℂ) → ∀ u, Plan692 (edgeVars1286 Q u) (col1276 Q u) (levels1276 Q u))
    (R : ∀ τ u, Run692 K (W τ u) τ)
    (Z : (K →+* ℂ) → ∀ u, Matrix (col1276 Q u) (col1276 Q u) (MvPolynomial (edgeVars1286 Q u) K))


variable (D₀ : PairData181)
  (Z₀ : Zoom (system196 D₀ (algebraMap K (AlgebraicClosure K)) (embedding196 K))) (v₀ : FinPlace K)
  (α β δ H : ℝ)
local notation "A₀" => system196 D₀ (algebraMap K (AlgebraicClosure K)) (embedding196 K)


open Sensor Profile ProbeCalculus.World
variable (τ : K →+* ℂ) (u : Fin Q.k)

local notation "Ω" => AlgebraicClosure K

variable {t : Z₀.I → ℝ} (ht : ∀ i, 0 < t i)
    (hlim : Tendsto (fun i => (Z₀.b i:ℝ) * t i) Z₀.U (𝓝 κ))
    (hfix : 0 < κ → ∀ i, (Z₀.b i:ℝ) * t i = κ)
    (z : ∀ i, (system196 D₀ (algebraMap K (AlgebraicClosure K)) (embedding196 K)).Ω v (t i))
local notation "N" => levels1276 Q u


local notation "L₀" => stage1326 D₀ Z₀ ht hlim hfix z

open ProbeCalculus.Internal.Ctx
variable (κ₀ : ℝ) (o : Option (K →+* ℂ))

theorem proof54 : spectral54 Z₀ v₀ := by
  intro hG hT D hD hd κ hk V n A hA hx φ hφ Q
  refine .of_forall fun a => ?_
  rcases split1284 Q with hn | ⟨h₁,h₂⟩
  · obtain ⟨U,hu,hu',hs,_,hm⟩ := clearing1259 Q V hx
    choose pp hp using fun i => choose1190 (A i) a
    let P₁ := insert v₀.resPrime (V.image fun v => v.resPrime)
    have hv₀ : v₀.resPrime ∈ P₁ := mem_insert_self ..
    have hp₁ : Nonempty P₁ := ⟨⟨_,hv₀⟩⟩
    have hv : ∀ v ∈ V, v.resPrime ∈ P₁ :=
      fun v h => mem_insert_of_mem (mem_image_of_mem _ h)
    have h := noGap1387 Q pp P₁ U hn D₀ Z₀ v₀ κ V hu hu' hs (fun i hi => (hm i hi).1)
      hp hk hv₀ hv hφ
    unfold gap1382 at h
    rw [sub_nonpos] at h
    have h0 : tilt1263 Q κ 0 none = 0 := by
      funext i j
      unfold tilt1263 raise1259
      cases Q.r i j <;> simp
    have hz (v : InfinitePlace K) (u : Fin n) : raise1259 Q κ 0 (some v) u =
        fun j => match Q.r u j with
        | some B => κ * B v
        | none => 0 := by
      funext j
      unfold raise1259
      cases Q.r u j <;> simp
    have he : raise1259 Q κ 0 none = 0 := h0
    simp only [marked1372,moved1378,h0,hz,he,Pi.zero_apply,mul_sum] at h
    rw [sum_comm] at h
    exact h
  · have := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
    exact (empty1284 Z₀ v₀ hk Q (valid196 (core196 D₀ _ _)) V a).le

example : spectral54 Z₀ v₀ := proof54 D₀ Z₀ v₀


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.proof54
