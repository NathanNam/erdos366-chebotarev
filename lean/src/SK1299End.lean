import SK1298End
import SK1291End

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
set_option maxHeartbeats 910000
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


def comparison1299 (κ H α ε β δ ρ : ℝ) (d : PairData181) (V₀ : Finset (FinPlace K))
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
  let y := base1297 Q pp P₀ U S α δ ρ j
  let S₀ := system196 d (G j).ι ((embedding196 K).comp (G j).σ)
  let B' := fun v : InfinitePlace (G j).F =>
    perturbed1167 S₀ (levels1276 Q) T r (c v) (last999 j) (S^2) j (W (g v)) (R (g v))
      (state1075 y (s v + (j:ℝ) • e) κ j H)
  let A₀ := system196 d (algebraMap K (AlgebraicClosure K)) (embedding196 K)
  let J₀ := (trial1297 Q pp P₀ U S off G Y hne β j hj).price A₀.arena
  let c₀ := J₀ A₀.cold y
  (∑ v ∈ V₀, v.place.weight * (c₀ - A₀.mean v (κ/j) (fun h => J₀ (A₀.lab h) y))) ≤
    ∑ v : InfinitePlace (G j).F, (Place.inf v).weight *
      (κ * ((∑ i, effective1288 Q i / 2) + leading1289 Q W (g v) ε) +
       remainder1290 Q pp P₀ U κ j +
       ((Body.view S₀.cold.lab T₀.tap + B' v).cost T₀.env - c₀) +
       (κ/ρ) * (J₀ A₀.cold (y + (-ρ) • remove1297 Q pp P₀ U α j) - c₀))

include Z in
theorem comparisonGrid1299 (hφ : ∀ v, InfinitePlace.mk (φ v) = v)
    (hx : ∀ i z, ((U i).x z:K) / ((U i).d:K) = arg1162 (A i.1.1) i.1.2 z)
    (hne : Nonempty (Ordinary1178 Q) ∨ Nonempty (Fin Q.k))
    (κ M C₀ L C ε : ℝ) (hk : 0 < κ) (hM : 0 ≤ M) (hc : 0 ≤ C) (he : 0 < ε)
    (h₀ : ∀ τ u, (W τ u).l = freq1186 (Q.c u) 0)
    (hl : ∀ τ u (j : Fin (W τ u).bs.length), ((W τ u).bs.get j).l = freq1186 (Q.c u) (j.val+1))
    (hC : ∀ {B : Type} [Field B] (d : K →+* B) (τ : B →+* ℂ) u s j i,
      ‖τ (sensor1285 Q pp d u s j i)‖ ≤ C)
    (hfit : ∀ τ u, fit1068 (W τ u) τ (fun _ => C₀) (C+1) ε M (R τ u) (Z τ u)) :

    ∀ᶠ S : ℝ in atTop, (∀ u, start1162 (Q.c u) S ≤ L*S) →
    ∃ m₀ b₀ : ℕ, ∀ {m : ℕ} [NeZero m], m₀ ≤ m →
    ∀ (G : ∀ j, Roots1292 K P₀ m j)
      (Y : ∀ j, Rig (G j).F (bundle1279 Q pp P₀ U j) (coords1262 Q)),
    (∀ j, (Y j).env = env1276 Q pp U (letters996 P₀ j)) →
    (∀ j, (Y j).coeff = array1279 Q pp P₀ U j (G j).w (G j).ι) →
    ∀ (off β δ ρ : ℝ), 0 < ρ → ∀ (d : PairData181) (V₀ : Finset (FinPlace K))
      (j : ℕ) (hj : 0 < j), b₀ ≤ j →
      comparison1299 Q pp P₀ U S off G Y hne W R κ M C₀ ε β δ ρ d V₀ j hj := by
  have H := full1291 Q pp P₀ U W R Z hφ hx hne κ M C₀ L C ε hk hM hc he h₀ hl hC hfit
  filter_upwards [H] with S H₀ ht
  obtain ⟨m₀,b₀,H₁⟩ := H₀ _ ht
  refine ⟨m₀,b₀,?_⟩
  intro m hm hm₀ G Y hY hA off β δ ρ hρ d V₀ j hj hj₀
  obtain ⟨T,hE,hT,hb,hs,h⟩ := H₁ m hm₀ j hj₀ (G j).ι (G j).ω (G j).ho (G j).w (G j).hw
    _ (separated1296 Q pp P₀ U S off β j) (position1275 Q (a:=a) S 0)
  rw [unique1296 Q pp P₀ U S off G Y hY hA β j hb hs _ T hE hT] at h
  exact h (auxPay1173 (ι:=coords1262 Q) (modes1297 Q) (mass1297 Q U)
    (C₀+1/2) j (bundle1279 Q pp P₀ U j)) d (G j).σ (G j).comp ρ hρ
    (weights1172 (initial1263 Q δ S) (modes1297 Q) (mass1297 Q U) (C₀+1/2) j ρ
      (bundle1279 Q pp P₀ U j)) V₀


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.comparison1299
#print axioms Erdos366.Skeleton.Neutral.comparisonGrid1299
