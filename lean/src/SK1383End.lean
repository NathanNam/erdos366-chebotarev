import SK1382End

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

variable [IsGalois ℚ K] [IsTotallyComplex K] [Nonempty P₀]

include hne in
theorem assembly1383 (V : Finset (FinPlace K))
    (hu : ∀ i, (U i).cut = (given1256 Q i).cut)
    (hx : ∀ i z, ((U i).x z:K) / ((U i).d:K) = arg1162 (A i.1.1) i.1.2 z)
    (hs : ∀ i v, v ∉ V → (v : FinPlace K).abv ((U i).d:K) = 1)
    (hM : ∀ i, mode1178 Q i = true → (U i).d = 1)
    (hp : ∀ i, starts1190 (A i) a (pp i))
    (hk : 0 < κ₀) (hv₀ : v₀.resPrime ∈ P₀)
    (hv : ∀ v ∈ V, v.resPrime ∈ P₀)
    (hφ : ∀ v, InfinitePlace.mk (φ v) = v) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0,
      gap1382 Q (a:=a) D₀ Z₀ v₀ δ κ₀ V hk ≤ κ₀ * (allowance1377 Q ε + tail1379 Q α) := by
  obtain ⟨β,L,R₀,_,ha,_,_,h⟩ :=
    centered1312 Q pp P₀ U hne D₀ Z₀ v₀ hφ hx (fun i => congrArg Cut.I (hu i)) hk
  obtain ⟨W,R,_,hl,hn,_,hgrid⟩ := h α ε hε
  have hF := weighted1381 Q pp P₀ U hne D₀ Z₀ v₀ α β κ₀ V hu hx hs hM hp ha hk hv₀ hv
  have hA := weighted1380 Q pp P₀ U hne W R D₀ Z₀ v₀ α β κ₀ V hu hx hs hl hp hv₀ ha hφ hM hn ε
  obtain ⟨off,hf,ha'⟩ := (hF.and hA).exists
  obtain ⟨H,hH⟩ := hgrid.exists
  filter_upwards [hf,ha'] with δ hf' ha''
  have hη : Tendsto (fun η => κ₀ * (allowance1377 Q ε + tail1379 Q α) + slack1382 V η)
      (𝓝[>] 0) (𝓝 (κ₀ * (allowance1377 Q ε + tail1379 Q α))) := by
    simpa only [add_zero] using (zero1382 V).const_add (κ₀ * (allowance1377 Q ε + tail1379 Q α))
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hη ?_
  filter_upwards [self_mem_nhdsWithin] with η hη'
  have hη₀ : 0 < η := hη'
  have hlimit := ((((penalty1379 Q U α R₀ hu).const_add (allowance1377 Q ε)).sub_const
    (fixed1377 Q α)).const_mul κ₀).add_const (slack1382 V η)
  rw [show allowance1377 Q ε + (fixed1377 Q α + tail1379 Q α) - fixed1377 Q α =
    allowance1377 Q ε + tail1379 Q α by abel] at hlimit
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hlimit ?_
  filter_upwards [hH,hf' η hη₀,ha'' η hη₀ H] with S hS h₁ h₂
  obtain ⟨m,G,Y,_,he,hc,hsim⟩ := hS
  obtain ⟨j,hj,hj',hj''⟩ :=
    ((h₁ G Y he hc).and ((h₂ G Y he hc).and (hsim off δ V η hη₀))).exists
  exact account1382 Q U (a:=a) D₀ Z₀ v₀ α δ κ₀ V hk hs ε η (error1297 Q U S α R₀)
    _ _ hj hj' hj''


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.assembly1383
