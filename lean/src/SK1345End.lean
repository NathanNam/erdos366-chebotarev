import SK1344End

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
set_option maxHeartbeats 650000

theorem total1345 {ι J : Type} [Fintype J] (v : Ultrafilter ι) (P : J → Asymptotic v)
    (x B : J → ℝ) (κ s : ℝ) :
    (∑ i, (P i + Asymptotic.const v (-(κ * x i) + B i/s))) =
      (∑ i, P i) + Asymptotic.const v (-(κ * ∑ i, x i) + (∑ i, B i)/s) := by
  rw [sum_add_distrib,← map_sum,sum_add_distrib,sum_neg_distrib,← mul_sum,← sum_div]

theorem family1345 (κ : ℝ)
    (hl : ∀ u, ∀ k : Fin (W τ u).bs.length, ((W τ u).bs.get k).l = freq1186 (Q.c u) (k.val+1))
    (hp : ∀ i, starts1190 (A i) a (pp i)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s : ℝ in atTop,
    let L := L₀
    ∀ (c : ℝ), (∀ i, c + ((A i).level:ℝ)*s ≤ a) →
    ∀ (T : L.ι → Type) [∀ j, Finite (T j)] [∀ j, Nonempty (T j)]
      (Γ : ProbeCalculus.Internal.Ctx L.series T) (y : ∀ j, T j → sample1254 pp),
    (sheets1254 pp L (shifts1256 A a s c)).Ext Γ y →
    ∀ V : Read L.series (fun _ => pageEnv1195 pp),
    let J := fun i => raw1343 Q pp P₀ U s W R D₀ Z₀ v₀ α δ H τ i κ
    let t' := fun _ : L.ι => up c
    let B' := fun i => move1338 (J i) (-t')
    let r := fun i => req1336 L pp s c (Q.c i)
    let P := fun i => charge1336 L s (Q.c i) P₀ + drift1338 (J i) (-t')
    amount1247 (attach1247 (joined1248 B') Γ y) (fun j x => y j x.1) V -
      amount1247 Γ y (V ⊔ univ.sup r) ≤
        (∑ i, P i) + Asymptotic.const L.U (-(κ * ∑ i, saving1343 Q W τ i) + B/s) := by
  choose B hB h using fun i => retained1344 Q pp P₀ U W R D₀ Z₀ v₀ α δ H τ i κ (hl i) hp
  refine ⟨∑ i, B i, sum_nonneg (fun i _ => hB i),?_⟩
  filter_upwards [eventually_all.mpr h] with s hs L c hc T _ _ Γ y he V J t' B' r P
  let z := fun i => P i + Asymptotic.const L.U (-(κ * saving1343 Q W τ i) + B i/s)
  have step : upper1317 B' Γ y r z := by
    intro i D _ _ Λ f hf W'
    exact hs i c hc D Λ (fun k x => y k (f k x)) (he.trans hf) W'
  refine (batch1317 Γ y B' r z V step).trans_eq ?_
  exact total1345 L.U P (saving1343 Q W τ) B κ s


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.total1345
#print axioms Erdos366.Skeleton.Neutral.family1345
