import SK1339End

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
set_option maxHeartbeats 8500000

theorem family1340 (hp : ∀ i, starts1190 (A i) a (pp i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℝ in atTop,
    ∀ (v : FinPlace K), v.resPrime ∈ P₀ →
    ∀ (κ : ℝ) (t : Z₀.I → ℝ) (ht : ∀ i, 0 < t i)
      (hlim : Tendsto (fun i => (Z₀.b i:ℝ) * t i) Z₀.U (𝓝 κ))
      (hfix : 0 < κ → ∀ i, (Z₀.b i:ℝ) * t i = κ)
      (z : ∀ i, (A₀).Ω v (t i)),
    let L := stage1326 D₀ Z₀ ht hlim hfix z
    ∀ (α δ c : ℝ), (∀ i, c + ((A i).level:ℝ)*s ≤ a) →
    ∀ (T : L.ι → Type) [∀ j, Finite (T j)] [∀ j, Nonempty (T j)]
      (Γ : ProbeCalculus.Internal.Ctx L.series T) (y : ∀ j, T j → sample1254 pp),
    (sheets1254 pp L (shifts1256 A a s c)).Ext Γ y →
    ∀ W : Read L.series (fun _ => pageEnv1195 pp),
    let B := fun i => raw1339 Q pp P₀ U s D₀ Z₀ α δ i ht hlim hfix z
    let t' := fun _ : L.ι => up c
    let R := fun i => move1338 (B i) (-t')
    let V := fun i => req1336 L pp s c (Q.c i)
    let P := fun i => charge1336 L s (Q.c i) P₀ + drift1338 (B i) (-t')
    ∃ e : ℝ, |e| ≤ C/s ∧
      amount1247 (attach1247 (joined1248 R) Γ y) (fun j x => y j x.1) W -
      amount1247 Γ y (W ⊔ univ.sup V) =
        (∑ i, P i) + Asymptotic.const L.U e := by
  choose C hC hs using fun i => single1339 Q pp P₀ U D₀ Z₀ i hp
  refine ⟨∑ i, C i, sum_nonneg (fun i _ => hC i),?_⟩
  filter_upwards [eventually_all.mpr hs] with s h v hv κ t ht hlim hfix z L α δ c hc T _ _ Γ y he W B t' R V P
  have hstep : changes1250 R Γ y V P (fun i => C i / s) := by
    intro i H _ _ Λ f hf W'
    exact h i v hv κ t ht hlim hfix z α δ c hc H Λ (fun k x => y k (f k x)) (he.trans hf) W'
  obtain ⟨e,h₁,h₂⟩ := batch1250 Γ y R V P (fun i => C i / s) W hstep
  refine ⟨e,?_,h₂⟩
  rwa [sum_div]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.family1340
