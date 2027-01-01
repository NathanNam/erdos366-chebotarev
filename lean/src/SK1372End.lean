import SK1371End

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

def ratio1372 (i : Ordinary1178 Q) :=
  (given1256 Q i).cut.I.mass * (1/(band1178 Q i).lo - 1/(band1178 Q i).hi)

def loss1372 (v : FinPlace K) :=
  ∑ i, ratio1372 Q i * Real.log (v.abv (denominators1263 Q U i))

def marked1372 (hk : 0 < κ₀) (v : FinPlace K) :=
  let Δ := tilt1263 Q κ₀ δ none
  ∑ i, (value1162 (Z₀.coldLab v₀) (A i) a (Δ i) - Z₀.mean v κ₀
    (fun z => value1162 (Z₀.thermalLab hk z) (A i) a (Δ i)))

theorem finite1372 (hk : 0 < κ₀) (v : FinPlace K) :
    value1365 Q U (a:=a) α δ κ₀ none (Z₀.coldLab v₀) -
      Z₀.mean v κ₀ (fun z => value1365 Q U (a:=a) α δ κ₀ none (Z₀.thermalLab hk z)) =
    marked1372 Q (a:=a) D₀ Z₀ v₀ δ κ₀ hk v - κ₀ * loss1372 Q U v := by
  unfold value1365 marked1372
  dsimp only
  rw [Mean.sub,Mean.const,Mean.sum, sum_sub_distrib]
  have h : (∑ i, correction1361 (v:=v₀) (κ:=0) Q U (base1263 Q U (arg1178 Q Unit) κ₀ α none)
        (tail1263 Q U κ₀ none) (tilt1257 Q (tilt1263 Q κ₀ δ none)) i) -
      (∑ i, correction1361 (v:=v) (κ:=κ₀) Q U (base1263 Q U (arg1178 Q Unit) κ₀ α none)
        (tail1263 Q U κ₀ none) (tilt1257 Q (tilt1263 Q κ₀ δ none)) i) = κ₀ * loss1372 Q U v := by
    rw [← sum_sub_distrib,loss1372,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold correction1361 ratio1372 denominators1263 Win.slope
    ring
  rw [← h]
  abel


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.ratio1372
#print axioms Erdos366.Skeleton.Neutral.loss1372
#print axioms Erdos366.Skeleton.Neutral.marked1372
#print axioms Erdos366.Skeleton.Neutral.finite1372
