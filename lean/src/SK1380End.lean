import SK1379End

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
local notation "L₀" => Z₀.coldLab v₀


open ProbeCalculus.Internal.Ctx
variable [IsGalois ℚ K]
local notation "N₀" => levels1276 Q u
local notation "D₁" => col1276 Q u
set_option maxHeartbeats 5500000

variable [Nonempty P₀] (κ₀ : ℝ)
def final1380 (ε : ℝ) (v : InfinitePlace K) :=
  moved1378 Q (a:=a) D₀ Z₀ v₀ δ κ₀ v +
    κ₀ * (arch1162 A Q v + infinite1375 Q U v + allowance1377 Q ε - fixed1377 Q α)

theorem weighted1380 (V : Finset (FinPlace K))
    (hu : ∀ i, (U i).cut = (given1256 Q i).cut)
    (hx : ∀ i z, ((U i).x z:K) / ((U i).d:K) = arg1162 (A i.1.1) i.1.2 z)
    (hs : ∀ i v, v ∉ V → (v : FinPlace K).abv ((U i).d:K) = 1)
    (hl : ∀ τ u, ∀ k : Fin (W τ u).bs.length, ((W τ u).bs.get k).l = freq1186 (Q.c u) (k.val+1))
    (hp : ∀ i, starts1190 (A i) a (pp i)) (hv : v₀.resPrime ∈ P₀) (ha : -a ≤ β)
    (hφ : ∀ v, InfinitePlace.mk (φ v) = v)
    (hM : ∀ i, mode1178 Q i = true → (U i).d = 1)
    (hn : ∀ τ u, combined1187 Q α τ u (W τ u) =
      nodeTotal1162 A (Q.c u) (InfinitePlace.mk τ) (φ (InfinitePlace.mk τ))) (ε : ℝ) :
    ∀ᶠ off : ℝ in atBot, ∀ᶠ δ : ℝ in 𝓝[>] 0,
    ∀ η : ℝ, 0 < η → ∀ H : ℝ, ∀ᶠ S : ℝ in atTop,
    ∀ {m : ℕ} (G : ∀ j, Roots1292 K P₀ m j)
      (Y : ∀ j, Rig (G j).F (bundle1279 Q pp P₀ U j) (coords1262 Q)),
    (∀ j, (Y j).env = env1276 Q pp U (letters996 P₀ j)) →
    (∀ j, (Y j).coeff = array1279 Q pp P₀ U j (G j).w (G j).ι) →
    ∀ᶠ j in Z₀.U,
      (∑ v : InfinitePlace (G (Z₀.b j)).F, (Place.inf v).weight *
        (main1308 Q W κ₀ ε (v.embedding.comp (G (Z₀.b j)).ι) +
          (arch1312 Q pp P₀ U S off G Y hne W R D₀ Z₀ v₀ α β δ H κ₀ j v -
          cold1312 Q pp P₀ U S off G Y hne D₀ Z₀ v₀ α β δ j))) ≤
      ∑ v : InfinitePlace K, (Place.inf v).weight *
        (final1380 Q U (a:=a) D₀ Z₀ v₀ α δ κ₀ ε v + (η + η + η)) := by
  have hp' := eventually_all.mpr fun τ => perturbed1368 Q pp P₀ U W R D₀ Z₀ v₀ α β τ
    κ₀ V hu hx hs (hl τ) hp hv ha
  have hr := cold1373 Q pp P₀ U hne D₀ Z₀ v₀ α β κ₀ V hu hx hs hM hp ha
  filter_upwards [hp',hr] with off h₁ h₂
  filter_upwards [eventually_all.mpr h₁,h₂] with δ h₃ h₄ η hη H
  filter_upwards [eventually_all.mpr (fun τ => h₃ τ η hη H),h₄ hv η hη] with S hS hb m G Y he hc
  refine weighted1321 Q pp P₀ U S off G Y he hc hne W R D₀ Z₀ v₀ α β δ H hM hu hx κ₀ ε
    (fun v => final1380 Q U (a:=a) D₀ Z₀ v₀ α δ κ₀ ε v + (η + η + η)) ?_
  intro τ
  have h' := hS τ
  dsimp only at h'
  rw [← Asymptotic.mk_const, Asymptotic.mk_le] at h'
  filter_upwards [h' η hη, (L₀).eventually_fst.mpr (hb G Y he hc)] with i hu' hl'
  have h := combined1378 Q U (a:=a) W D₀ Z₀ v₀ α δ τ κ₀ ε hφ hM (hn τ)
  unfold final1380 centered1321
  rw [← h]
  linarith only [hu',(abs_le.mp hl').1]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.final1380
#print axioms Erdos366.Skeleton.Neutral.weighted1380
