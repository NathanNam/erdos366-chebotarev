import SK1307End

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


def thermal1308 (κ : ℝ) (j : ℕ) (hj : 0 < j) (v : FinPlace K) :=
  let J₀ := (trial1297 Q pp P₀ U S off G Y hne β j hj).price (A₀).arena
  let y := clean1298 Q pp P₀ U j S α δ
  (A₀).mean v (κ/j) (fun z => J₀ ((A₀).lab z) y)

def between1308 (κ : ℝ) (j : ℕ) (hj : 0 < j) (v : InfinitePlace (G j).F) (p : PriceAt D₀.r.field) :=
  price1307 Q pp P₀ U S off G Y hne W R D₀ α β δ H κ j hj v p -
    (trial1297 Q pp P₀ U S off G Y hne β j hj).price (A₀).arena p
      (clean1298 Q pp P₀ U j S α δ)

def main1308 (κ ε : ℝ) (τ : K →+* ℂ) :=
  κ * ((∑ i, effective1288 Q i / 2) + leading1289 Q W τ ε)

def inequality1308 (κ ε : ℝ) (V : Finset (FinPlace K))
    (j : ℕ) (hj : 0 < j) (p : PriceAt D₀.r.field) (B : ℝ) :=
  let cold := (trial1297 Q pp P₀ U S off G Y hne β j hj).price (A₀).arena p
    (clean1298 Q pp P₀ U j S α δ)
  (∑ v ∈ V, v.place.weight * (cold - thermal1308 Q pp P₀ U S off G Y hne D₀ α β δ κ j hj v)) ≤
    (∑ v : InfinitePlace (G j).F, (Place.inf v).weight *
      (main1308 Q W κ ε (v.embedding.comp (G j).ι) +
        between1308 Q pp P₀ U S off G Y hne W R D₀ α β δ H κ j hj v p)) + B

theorem compare1308 (κ ε : ℝ) (V : Finset (FinPlace K))
    (j : ℕ) (hj : 0 < j) (B : ℝ)
    (h : direct1306 Q pp P₀ U S off G Y hne W R κ H α ε β δ B D₀ V j hj)
    (p : PriceAt D₀.r.field) (η : ℝ)
    (hc : let J₀ := (trial1297 Q pp P₀ U S off G Y hne β j hj).price (A₀).arena
          let y := clean1298 Q pp P₀ U j S α δ
          J₀ p y ≤ J₀ (A₀).cold y)
    (hp : ∀ v : InfinitePlace (G j).F,
        let P := price1307 Q pp P₀ U S off G Y hne W R D₀ α β δ H κ j hj v
        P (A₀).cold < P p + η) :
    inequality1308 Q pp P₀ U S off G Y hne W R D₀ α β δ H κ ε V j hj p
      (remainder1290 Q pp P₀ U κ j + η + B) := by
  let d := remainder1290 Q pp P₀ U κ j
  let c := fun q => (trial1297 Q pp P₀ U S off G Y hne β j hj).price (A₀).arena q
    (clean1298 Q pp P₀ U j S α δ)
  let t := thermal1308 Q pp P₀ U S off G Y hne D₀ α β δ κ j hj
  let a := fun (v : InfinitePlace (G j).F) => main1308 Q W κ ε (v.embedding.comp (G j).ι)
  let P := price1307 Q pp P₀ U S off G Y hne W R D₀ α β δ H κ j hj
  change (∑ v ∈ V, v.place.weight * (c (A₀).cold - t v)) ≤
    (∑ v : InfinitePlace (G j).F, (Place.inf v).weight *
      (a v + d + (P v (A₀).cold - c (A₀).cold))) + B at h
  unfold inequality1308
  dsimp only
  refine le_trans (le_trans ?_ h) ?_
  · exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (sub_le_sub hc le_rfl) v.place.weight_pos.le
  rw [← add_assoc]
  refine add_le_add ?_ le_rfl
  have e : ∑ v : InfinitePlace (G j).F, (Place.inf v).weight * (d + η) = d + η := by
    rw [← sum_mul,Place.sum_weight_inf,one_mul]
  change _ ≤ _ + (d + η)
  conv_rhs => rhs; rw [← e]
  rw [← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Place.inf v).weight_pos.le
  change _ ≤ a v + (P v p - c p) + (d + η)
  have hl : P v (A₀).cold < P v p + η := hp v
  have hk : c p ≤ c (A₀).cold := hc
  linarith only [hl,hk]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.thermal1308
#print axioms Erdos366.Skeleton.Neutral.between1308
#print axioms Erdos366.Skeleton.Neutral.main1308
#print axioms Erdos366.Skeleton.Neutral.inequality1308
#print axioms Erdos366.Skeleton.Neutral.compare1308
