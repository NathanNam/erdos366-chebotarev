import SK1381End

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

def gap1382 (V : Finset (FinPlace K)) (hk : 0 < κ₀) :=
  (∑ v ∈ V, v.place.weight * marked1372 Q (a:=a) D₀ Z₀ v₀ δ κ₀ hk v) -
  ∑ v : InfinitePlace K, (Place.inf v).weight *
    (moved1378 Q (a:=a) D₀ Z₀ v₀ δ κ₀ v + κ₀ * arch1162 A Q v)

def slack1382 (V : Finset (FinPlace K)) (η : ℝ) :=
  (η + η + η) + η + ∑ v ∈ V, v.place.weight * η

theorem zero1382 (V : Finset (FinPlace K)) :
    Tendsto (slack1382 V) (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous (slack1382 V) := by unfold slack1382; fun_prop
  have h' : Tendsto (slack1382 V) (𝓝[>] 0) (𝓝 (slack1382 V 0)) :=
    h.continuousWithinAt
  rw [show slack1382 V 0 = 0 by simp [slack1382]] at h'
  exact h'

theorem account1382 (V : Finset (FinPlace K)) (hk : 0 < κ₀)
    (hs : ∀ i v, v ∉ V → (v : FinPlace K).abv ((U i).d:K) = 1)
    (ε η p x y : ℝ)
    (hf : totals1381 Q U (a:=a) D₀ Z₀ v₀ δ κ₀ V hk ≤ x + ∑ v ∈ V, v.place.weight * η)
    (ha : y ≤ ∑ v : InfinitePlace K, (Place.inf v).weight *
      (final1380 Q U (a:=a) D₀ Z₀ v₀ α δ κ₀ ε v + (η + η + η)))
    (hc : x ≤ y + (κ₀ * p + η)) :
    gap1382 Q (a:=a) D₀ Z₀ v₀ δ κ₀ V hk ≤
      κ₀ * (allowance1377 Q ε + p - fixed1377 Q α) + slack1382 V η := by
  have hz := congrArg (κ₀ * ·) (cancel1375 Q U V hs)
  simp only [mul_add,mul_sum,mul_zero] at hz
  have hweight (b : ℝ) : ∑ v : InfinitePlace K, (Place.inf v).weight * b = b := by
    rw [← sum_mul,Place.sum_weight_inf,one_mul]
  unfold totals1381 at hf
  unfold final1380 at ha
  unfold gap1382 slack1382
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,hweight] at hf ha ⊢
  simp only [mul_left_comm κ₀] at hz
  linarith only [hz,hf,ha,hc]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.gap1382
#print axioms Erdos366.Skeleton.Neutral.slack1382
#print axioms Erdos366.Skeleton.Neutral.zero1382
#print axioms Erdos366.Skeleton.Neutral.account1382
