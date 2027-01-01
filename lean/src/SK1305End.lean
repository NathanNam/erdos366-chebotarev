import SK1304End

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
set_option maxHeartbeats 1450000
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


theorem weighted1305 {E : Type} [Field E] [NumberField E] (x y c c₀ f h : ℝ)
    (M B B₀ : InfinitePlace E → ℝ) (hx : x ≤ y + f * (c₀-c))
    (hy : y ≤ ∑ v, (Place.inf v).weight * (M v + (B v - c) + h * (c₀ - c)))
    (hb : ∀ v, B v ≤ B₀ v) :
    x ≤ (∑ v, (Place.inf v).weight * (M v + (B₀ v - c₀))) + (f + 1 + h) * (c₀ - c) := by
  have hl : y ≤ (∑ v, (Place.inf v).weight * (M v + (B₀ v - c₀))) + (1+h)*(c₀-c) := by
    have ht : ∑ v : InfinitePlace E, (Place.inf v).weight * ((1+h)*(c₀-c)) = (1+h)*(c₀-c) := by
      rw [← sum_mul,Place.sum_weight_inf,one_mul]
    conv_rhs => rhs; rw [← ht]
    rw [← sum_add_distrib]
    refine hy.trans (sum_le_sum fun v _ => ?_)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [hb v]) (Place.inf v).weight_pos.le
  linarith only [hx,hl]

def cleanComparison1305 (κ H α ε β δ ρ : ℝ) (d : PairData181) (V₀ : Finset (FinPlace K))
    (j : ℕ) (hj : 0 < j) :=
  let T := sumTrial1296 Q pp P₀ U S off G Y β j hj
    (size1281 Q pp P₀ U j (Classical.arbitrary P₀) hne)
    (separated1296 Q pp P₀ U S off β j)
  let g := fun v : InfinitePlace (G j).F => v.embedding.comp (G j).ι
  let r := samples1143 (D:=col1276 Q) (N:=levels1276 Q)
    (lift1280 Q pp P₀ U j (G j).ι) (word1135 P₀ j (G j).w)
  let hr := integral1145 (D:=col1276 Q) (N:=levels1276 Q) P₀ j (G j).w (G j).hw
    (lift1280 Q pp P₀ U j (G j).ι) (allIntegral1296 Q pp P₀ U G j)
  let c := fun (v : InfinitePlace (G j).F) u => mirror1125 v.embedding (r u)
  let s := fun v : InfinitePlace (G j).F => change1076 (W (g v)) (radius1291 Q pp P₀ U j α (g v))
    (P:=Mark1106 (col1276 Q) (last999 j))
  let e := addFee1158 (D:=col1276 Q) (N:=levels1276 Q) (n:=last999 j)
    (auxPay1173 (ι:=coords1262 Q) (modes1297 Q) (mass1297 Q U)
      (α+1/2) j (bundle1279 Q pp P₀ U j))
  let T₀ := joint1106 (levels1276 Q) T r (last999 j) (S^2) hr
  let y := clean1298 Q pp P₀ U j S α δ
  let S₀ := system196 d (G j).ι ((embedding196 K).comp (G j).σ)
  let B' := fun v : InfinitePlace (G j).F =>
    perturbed1167 S₀ (levels1276 Q) T r (c v) (last999 j) (S^2) j (W (g v)) (R (g v))
      (state1075 y (s v + (j:ℝ) • e) κ j H)
  let A₀ := system196 d (algebraMap K (AlgebraicClosure K)) (embedding196 K)
  let J₀ := (trial1297 Q pp P₀ U S off G Y hne β j hj).price A₀.arena
  let c₀ := J₀ A₀.cold y
  let c₁ := J₀ A₀.cold (base1297 Q pp P₀ U S α δ ρ j)
  0 ≤ c₀ - c₁ ∧
  (∑ v ∈ V₀, v.place.weight * (c₀ - A₀.mean v (κ/j) (fun h => J₀ (A₀.lab h) y))) ≤
    (∑ v : InfinitePlace (G j).F, (Place.inf v).weight *
      (κ * ((∑ i, effective1288 Q i / 2) + leading1289 Q W (g v) ε) +
       remainder1290 Q pp P₀ U κ j +
       ((Body.view S₀.cold.lab T₀.tap + B' v).cost T₀.env - c₀))) +
      ((∑ v ∈ V₀, v.place.weight) + 1 + κ/ρ) * (c₀ - c₁)

theorem remove1305 (κ H α ε β δ ρ : ℝ) (d : PairData181) (V₀ : Finset (FinPlace K))
    (j : ℕ) (hj : 0 < j) (hu : ∀ i, (U i).cut.I = (given1256 Q i).cut.I)
    (hρ : 0 ≤ ρ)
    (hc : comparison1299 Q pp P₀ U S off G Y hne W R κ H α ε β δ ρ d V₀ j hj) :
    cleanComparison1305 Q pp P₀ U S off G Y hne W R κ H α ε β δ ρ d V₀ j hj := by
  unfold cleanComparison1305
  intro T g r hr c s e T₀ y S₀ B' A₀ J₀ c₀ c₁
  have := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  have hl := loss1302 Q pp P₀ U S off G Y hne α β δ ρ A₀ j hj (core196 d _ _) hρ
  let y' := base1297 Q pp P₀ U S α δ ρ j
  let P := fun v : InfinitePlace (G j).F =>
    perturbed1167 S₀ (levels1276 Q) T r (c v) (last999 j) (S^2) j (W (g v)) (R (g v))
      (state1075 y' (s v + (j:ℝ) • e) κ j H)
  refine ⟨hl.1,weighted1305 (E:=(G j).F) _ _ c₁ c₀ _ (κ/ρ)
    (fun v => κ * ((∑ i, effective1288 Q i / 2) + leading1289 Q W (g v) ε) +
       remainder1290 Q pp P₀ U κ j)
    (fun v => (Body.view S₀.cold.lab T₀.tap + P v).cost T₀.env)
    (fun v => (Body.view S₀.cold.lab T₀.tap + B' v).cost T₀.env)
    (hl.2 V₀ (κ/j)) ?_ ?_⟩
  · dsimp only [comparison1299] at hc
    rw [cancel1298] at hc
    exact hc
  intro v
  let a' := radii1177 (arg1178 Q Unit) (temp1178 Q) (mode1178 Q) (denominators1263 Q U)
    (bound1178 Q) (g v)
  have hs : radius1291 Q pp P₀ U j α (g v) =
      mixedRadius1176 (X:=bundle1279 Q pp P₀ U j) (modes1297 Q) a' (mass1297 Q U) (α+1/2) j := by
    rw [matching1298 Q U hu]
    rfl
  dsimp only [P,B',s]
  rw [hs]
  exact arch1304 (Y j) j hj (size1281 Q pp P₀ U j (Classical.arbitrary P₀) hne)
    (levels1276 Q) r (fun u => freq1186 (Q.c u)) (fun u => start1162 (Q.c u) S) S
    (fun _ => 1) α (initial1263 Q δ S) _ (separated1296 Q pp P₀ U S off β j)
    (position1275 Q (a:=a) S 0) S₀ (c v) (W (g v)) (R (g v))
    (modes1297 Q) (mass1297 Q U) (α+1/2) κ H a' hρ


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.weighted1305
#print axioms Erdos366.Skeleton.Neutral.cleanComparison1305
#print axioms Erdos366.Skeleton.Neutral.remove1305
