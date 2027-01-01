import SK1385End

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



theorem cold1386 (θ : Option (InfinitePlace K)) (i : Fin n) :
    let f := fun δ => value1162 (Z₀.coldLab v₀) (A i) a (raise1259 Q κ₀ δ θ i)
    Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := by
  intro f
  exact follow1385 (A i) f fun δ h => move1385 Q (a:=a) δ κ₀ (Z₀.coldLab v₀) θ i h

theorem limit1386 (V : Finset (FinPlace K)) (hk : 0 < κ₀) :
    Tendsto (fun δ => gap1382 Q (a:=a) D₀ Z₀ v₀ δ κ₀ V hk) (𝓝[>] 0)
      (𝓝 (gap1382 Q (a:=a) D₀ Z₀ v₀ 0 κ₀ V hk)) := by
  have h := cold1386 Q (a:=a) D₀ Z₀ v₀ κ₀
  unfold gap1382 marked1372 moved1378
  dsimp only
  apply Tendsto.sub
  · refine tendsto_finsetSum (s:=_) fun v _ => Tendsto.const_mul _ ?_
    exact tendsto_finsetSum (s:=_) fun i _ =>
      (h none i).sub (means1385 Q (a:=a) D₀ Z₀ κ₀ hk v i)
  refine tendsto_finsetSum (s:=_) fun v _ => Tendsto.const_mul _ ?_
  exact (tendsto_finsetSum (s:=_) fun i _ => (h (some v) i).sub (h none i)).add_const _

variable [IsGalois ℚ K] [IsTotallyComplex K] [Nonempty P₀]
include hne in
theorem unmarked1386 (V : Finset (FinPlace K))
    (hu : ∀ i, (U i).cut = (given1256 Q i).cut)
    (hx : ∀ i z, ((U i).x z:K) / ((U i).d:K) = arg1162 (A i.1.1) i.1.2 z)
    (hs : ∀ i v, v ∉ V → (v : FinPlace K).abv ((U i).d:K) = 1)
    (hM : ∀ i, mode1178 Q i = true → (U i).d = 1)
    (hp : ∀ i, starts1190 (A i) a (pp i))
    (hk : 0 < κ₀) (hv₀ : v₀.resPrime ∈ P₀)
    (hv : ∀ v ∈ V, v.resPrime ∈ P₀)
    (hφ : ∀ v, InfinitePlace.mk (φ v) = v) (ε : ℝ) (hε : 0 < ε) :
    gap1382 Q (a:=a) D₀ Z₀ v₀ 0 κ₀ V hk ≤ κ₀ * (allowance1377 Q ε + tail1379 Q α) := by
  apply le_of_tendsto (limit1386 Q (a:=a) D₀ Z₀ v₀ κ₀ V hk)
  exact assembly1383 Q pp P₀ U hne D₀ Z₀ v₀ α κ₀ V hu hx hs hM hp hk hv₀ hv hφ ε hε


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cold1386
#print axioms Erdos366.Skeleton.Neutral.limit1386
#print axioms Erdos366.Skeleton.Neutral.unmarked1386
