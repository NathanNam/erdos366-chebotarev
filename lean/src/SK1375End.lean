import SK1374End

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

def infinite1375 (v : InfinitePlace K) :=
  ∑ i, ratio1372 Q i * Real.log (v (denominators1263 Q U i))

theorem denominator1375 (V : Finset (FinPlace K)) (d : K)
    (hs : ∀ v : FinPlace K, v ∉ V → v.abv d = 1) :
    (∑ v : InfinitePlace K, (Place.inf v).weight * Real.log (v d)) +
      (∑ v ∈ V, v.place.weight * Real.log (v.abv d)) = 0 := by
  have h := Place.product_formula d
  erw [Place.finsum_split ((Place.hasFiniteSupport_log d).mul_right Place.weight)] at h
  rw [finsum_eq_sum_of_support_subset _ (s:=V)] at h
  · exact h
  intro v hv
  by_contra hn
  apply hv
  change v.place.weight * Real.log (v.abv d) = 0
  simp [hs v hn]

theorem cancel1375 (V : Finset (FinPlace K))
    (hs : ∀ i v, v ∉ V → (v : FinPlace K).abv ((U i).d:K) = 1) :
    (∑ v : InfinitePlace K, (Place.inf v).weight * infinite1375 Q U v) +
      (∑ v ∈ V, v.place.weight * loss1372 Q U v) = 0 := by
  unfold infinite1375 loss1372
  simp only [mul_sum]
  rw [sum_comm, sum_comm (s:=V), ← sum_add_distrib]
  refine sum_eq_zero fun i _ => ?_
  have h := congrArg (ratio1372 Q i * ·)
    (denominator1375 V (denominators1263 Q U i) (hs i))
  simp only [mul_add,mul_sum,mul_zero] at h
  simpa only [mul_left_comm (ratio1372 Q i)] using h


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.infinite1375
#print axioms Erdos366.Skeleton.Neutral.denominator1375
#print axioms Erdos366.Skeleton.Neutral.cancel1375
