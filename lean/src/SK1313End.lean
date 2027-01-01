import SK1312End
import SK1188End
import SK1189End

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


open Sensor Profile
variable (τ : K →+* ℂ) (u : Fin Q.k)

abbrev space1313 (j : ℕ) :=
  Layout1106 (col1276 Q) (levels1276 Q) (vars1291 Q pp P₀ U j) (last999 j)

def shift1313 (j : ℕ) : space1313 Q pp P₀ U j → ℝ :=
  let s := change1076 (W τ) (radius1291 Q pp P₀ U j α τ)
    (P:=Mark1106 (col1276 Q) (last999 j))
  let e := addFee1158 (D:=col1276 Q) (N:=levels1276 Q) (n:=last999 j)
    (auxPay1173 (ι:=coords1262 Q) (modes1297 Q) (mass1297 Q U)
      (α+1/2) j (bundle1279 Q pp P₀ U j))
  s + (j:ℝ) • e

abbrev edge1313 (j : ℕ) (x : Edge1074 (col1276 Q u) (levels1276 Q u)) :
    space1313 Q pp P₀ U j := place1076 u x

theorem first1313 (j : ℕ) (x : Edge1074 (col1276 Q u) (levels1276 Q u)) :
    clean1298 Q pp P₀ U j S α δ (edge1313 Q pp P₀ U u j x) =
      base1074 (freq1186 (Q.c u)) (start1162 (Q.c u) S) S x / j := rfl

theorem next1313 (j : ℕ) (x : Edge1074 (col1276 Q u) (levels1276 Q u)) :
    shift1313 Q pp P₀ U W α τ j (edge1313 Q pp P₀ U u j x) =
      (W τ u).ρ ((align1074 (W τ u)).symm x) := by
  change (W τ u).ρ ((align1074 (W τ u)).symm x) + (j:ℝ)*0 = _
  rw [mul_zero,add_zero]

theorem edgeWeights1313 (κ : ℝ) (i : Z₀.I)
    (v : InfinitePlace (G (Z₀.b i)).F) (x : Option (edgeVars1286 Q u)) :
    let φ := v.embedding.comp (G (Z₀.b i)).ι
    let L := W φ u
    let l := fun k : Fin (L.bs.length+1) => freq1186 (Q.c u) k.val
    let d := fun (k : Fin (L.bs.length+1)) z => κ * track691 L.bs L.e L.ρ z k
    let c := coeff962 l d (drop967 (start1162 (Q.c u) S) S (S^2))
    state1307 Q pp P₀ U S G W α δ H κ (Z₀.b i) v
      (edge1075 L (edge1313 Q pp P₀ U u (Z₀.b i)) x) =
      weight1056 L.labels Z₀ c (κ*H) i x := by
  intro φ L l d c
  exact onCold1075 L Z₀ (freq1186 (Q.c u)) (start1162 (Q.c u) S) S κ H
    (fun k => edge1313 Q pp P₀ U u (Z₀.b k))
    (fun k => clean1298 Q pp P₀ U (Z₀.b k) S α δ)
    (fun k => shift1313 Q pp P₀ U W α φ (Z₀.b k))
    (fun k => first1313 Q pp P₀ U S α δ u (Z₀.b k))
    (fun k => next1313 Q pp P₀ U W α φ u (Z₀.b k)) i x


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.space1313
#print axioms Erdos366.Skeleton.Neutral.shift1313
#print axioms Erdos366.Skeleton.Neutral.edge1313
#print axioms Erdos366.Skeleton.Neutral.first1313
#print axioms Erdos366.Skeleton.Neutral.next1313
#print axioms Erdos366.Skeleton.Neutral.edgeWeights1313
