import SK1376End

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

def headCost1377 (s : Σ i, col1276 Q i) :=
  head1297 Q s * (α + (log (head1297 Q s) - eulerMascheroniConstant)/2)

def fixed1377 :=
  (∑ i, rebate1374 Q α i) + ∑ s, headCost1377 Q α s

def allowance1377 (ε : ℝ) := ∑ _ : Fin Q.k, (ε + ε)

theorem cascade1377 (ε : ℝ) :
    leading1289 Q W τ ε - (∑ u, saving1343 Q W τ u) + (∑ s, headCost1377 Q α s) =
      (∑ u, combined1187 Q α τ u (W τ u)) + allowance1377 Q ε := by
  unfold leading1289
  rw [Fintype.sum_sigma, ← sum_sub_distrib, ← sum_add_distrib,
    allowance1377,← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  unfold combined1187 saving1343 headCost1377
  dsimp only [head1297,masses1186]
  have hb (a b c : ℝ) : a + ε + ε - b + c = a - b + c + (ε+ε) := by ring
  exact hb _ _ _

theorem join1377 (ε : ℝ) (hφ : ∀ v, InfinitePlace.mk (φ v) = v)
    (h : ∀ u, combined1187 Q α τ u (W τ u) =
      nodeTotal1162 A (Q.c u) (InfinitePlace.mk τ) (φ (InfinitePlace.mk τ))) :
    (∑ i, quoted1374 Q τ i) - (∑ i, rebate1374 Q α i) + leading1289 Q W τ ε -
      (∑ i, saving1343 Q W τ i) + fixed1377 Q α =
    arch1162 A Q (InfinitePlace.mk τ) + allowance1377 Q ε := by
  have h₁ := cascade1377 Q W α τ ε
  simp only [h] at h₁
  rw [← ordinary1376 Q τ hφ,add_assoc,← h₁,fixed1377]
  ring


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.headCost1377
#print axioms Erdos366.Skeleton.Neutral.fixed1377
#print axioms Erdos366.Skeleton.Neutral.allowance1377
#print axioms Erdos366.Skeleton.Neutral.cascade1377
#print axioms Erdos366.Skeleton.Neutral.join1377
