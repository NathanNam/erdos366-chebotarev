import SK1315End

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
variable [Nonempty P₀] (hne : Nonempty (Ordinary1178 Q) ∨ Nonempty (Fin Q.k))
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


def ordinary1316 (κ : ℝ) (i : Z₀.I) (v : InfinitePlace (G (Z₀.b i)).F) :=
  let j := Z₀.b i
  let T := sumTrial1296 Q pp P₀ U S off G Y β j (Z₀.b_pos i)
    (size1281 Q pp P₀ U j (Classical.arbitrary P₀) hne)
    (separated1296 Q pp P₀ U S off β j)
  let p := (A₀).lab (Z₀.cold v₀ i)
  let A₁ := system196 D₀ (G j).ι ((embedding196 K).comp (G j).σ)
  auxBody1155 T (some ∘ aux1106 (D:=col1276 Q) (n:=last999 j) (levels1276 Q))
    A₁.arena p (state1307 Q pp P₀ U S G W α δ H κ j v)

variable [IsGalois ℚ K]

theorem reading1316 (κ : ℝ) (i : (L₀).ι) (v : InfinitePlace (G (Z₀.b i.1)).F) :
    let j := Z₀.b i.1
    let T := sumTrial1296 Q pp P₀ U S off G Y β j (Z₀.b_pos i.1)
      (size1281 Q pp P₀ U j (Classical.arbitrary P₀) hne)
      (separated1296 Q pp P₀ U S off β j)
    let p := (A₀).lab (Z₀.cold v₀ i.1)
    let φ := v.embedding.comp (G j).ι
    let C : Body p.lab (bundle1279 Q pp P₀ U j) := ∑ u, (model1315 Q pp P₀ U S W R D₀ Z₀ v₀ α δ H φ u κ i).comap
      (map1315 Q pp P₀ U D₀ Z₀ v₀ u i)
    let O : Body p.lab (bundle1279 Q pp P₀ U j) := ordinary1316 Q pp P₀ U S off G Y hne W D₀ Z₀ v₀ α β δ H κ i.1 v
    price1307 Q pp P₀ U S off G Y hne W R D₀ α β δ H κ j (Z₀.b_pos i.1) v p =
      (Body.view p.lab T.tap +
        (O + C)).cost T.env := by
  intro j T p φ C O
  unfold price1307 pert1183
  dsimp only
  erw [Leg.place_sum]
  have h : (∑ u, physical1315 Q pp P₀ U S G W R D₀ Z₀ v₀ α δ H u κ i v) = C :=
    sum_congr rfl fun u _ => box1315 Q pp P₀ U S G W R D₀ Z₀ v₀ α δ H u κ i v
  erw [← h]
  rfl


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.ordinary1316
#print axioms Erdos366.Skeleton.Neutral.reading1316
