import SK1373End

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

def quoted1374 (i : Ordinary1178 Q) :=
  if mode1178 Q i = true then modeM1162 (A i.1.1) i.1.2 τ
  else (given1256 Q i).cut.I.mass * log 5 / (band1178 Q i).lo

def rebate1374 (i : Ordinary1178 Q) :=
  effective1288 Q i * (α + (1 - eulerMascheroniConstant)/2)

def saving1374 (i : Ordinary1178 Q) :=
  ratio1372 Q i * log ‖τ (denominators1263 Q U i)‖

def term1374 (i : Ordinary1178 Q) :=
  correction1361 (v:=v) (κ:=κ) Q U (base1263 Q U (arg1178 Q Unit) κ₀ α o)
    (tail1263 Q U κ₀ o) (tilt1257 Q (tilt1263 Q κ₀ δ o)) i

theorem difference1374 (hM : ∀ i, mode1178 Q i = true → (U i).d = 1)
    (i : Ordinary1178 Q) :
    term1374 (v:=v) (κ:=κ) Q U α δ κ₀ none i -
      term1374 (v:=v) (κ:=κ) Q U α δ κ₀ (some τ) i =
    κ₀ * (quoted1374 Q τ i + saving1374 Q U τ i - effective1288 Q i / 2 - rebate1374 Q α i) := by
  unfold term1374 correction1361 quoted1374 saving1374 ratio1372 rebate1374 effective1288
  rw [tiltEq1263,tiltEq1263]
  simp only [base1263, tail1263, baseShift1261, tailShift1261, expShift1261,
    scale1178 Q Unit τ i]
  cases hm : mode1178 Q i
  · simp only [Bool.false_eq_true, ite_false]
    ring
  · have hd : denominators1263 Q U i = 1 := by simp [denominators1263,hM i hm]
    simp only [ite_true,hd,map_one,norm_one,log_one]
    rw [← priceM1178 Q τ i α]
    unfold mass1178 given1256
    ring


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.quoted1374
#print axioms Erdos366.Skeleton.Neutral.rebate1374
#print axioms Erdos366.Skeleton.Neutral.saving1374
#print axioms Erdos366.Skeleton.Neutral.term1374
#print axioms Erdos366.Skeleton.Neutral.difference1374
