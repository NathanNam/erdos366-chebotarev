import SK1341End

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

def pulled1342 (κ : ℝ) (j : (L₀).ι) :=
  let q := model1315 Q pp P₀ U S W R D₀ Z₀ v₀ α δ H τ u κ
  let d := signal1162 (Q.c u) (algebraMap K Ω)
  (q j).comap
    (fun x : sample1254 pp × (Fin (N₀+1) × D₁ → alphabet998 (L₀) P₀ j) =>
      (actual1035 d (test1335 (L₀) pp) j x.1,x.2))

theorem physical1342 (κ : ℝ) (j : (L₀).ι) :
    (pulled1342 Q pp P₀ U S W R D₀ Z₀ v₀ α δ H τ u κ j).comap
      (fun x : bundle1279 Q pp P₀ U (Z₀.b j.1) =>
        (x.1.1,fun l : Fin (N₀+1) × D₁ => x.2 u l.2 l.1)) =
    (model1315 Q pp P₀ U S W R D₀ Z₀ v₀ α δ H τ u κ j).comap
      (map1315 Q pp P₀ U D₀ Z₀ v₀ u j) := by
  unfold pulled1342
  dsimp only
  rw [Body.comap_comap]
  rfl

theorem extend1342 (κ : ℝ) (T : (L₀).ι → Type) [∀ j, Finite (T j)]
    (y : ∀ j, T j → sample1254 pp) :
    let q := model1315 Q pp P₀ U S W R D₀ Z₀ v₀ α δ H τ u κ
    let w := pulled1342 Q pp P₀ U S W R D₀ Z₀ v₀ α δ H τ u κ
    let d := signal1162 (Q.c u) (algebraMap K Ω)
    let p := actual1035 d (fun j x i => (pp i).pr (y j x i))
    (fun j => (w j).comap
      (fun x : T j × (Fin (N₀+1) × D₁ → alphabet998 (L₀) P₀ j) => (y j x.1,x.2))) =
    (fun j => (q j).comap
      (fun x : T j × (Fin (N₀+1) × D₁ → alphabet998 (L₀) P₀ j) => (p j x.1,x.2))) := by
  intro q w d p
  funext j
  dsimp only [w,pulled1342]
  rw [Body.comap_comap]
  rfl


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pulled1342
#print axioms Erdos366.Skeleton.Neutral.physical1342
#print axioms Erdos366.Skeleton.Neutral.extend1342
