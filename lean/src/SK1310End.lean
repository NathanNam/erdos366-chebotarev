import SK1309End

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


def original1310 (j : ℕ) (hj : 0 < j) (p : PriceAt D₀.r.field) :=
  (trial1297 Q pp P₀ U S off G Y hne β j hj).price (system196 D₀
    (algebraMap K (AlgebraicClosure K)) (embedding196 K)).arena p
    (clean1298 Q pp P₀ U j S α δ)

theorem center1310 (κ ε : ℝ) (V : Finset (FinPlace K))
    (j : ℕ) (hj : 0 < j) (p : PriceAt D₀.r.field) (B : ℝ)
    (h : inequality1308 Q pp P₀ U S off G Y hne W R D₀ α β δ H κ ε V j hj p B)
    (D : ℝ) :
    let J₀ := original1310 Q pp P₀ U S off G Y hne D₀ α β δ j hj
    let c := J₀ p - D
    let N := fun v => (A₀).mean v (κ/j) (fun z => J₀ ((A₀).lab z) - D)
    let P := fun v => price1307 Q pp P₀ U S off G Y hne W R D₀ α β δ H κ j hj v p - D
    (∑ v ∈ V, v.place.weight * (c - N v)) ≤
      (∑ v : InfinitePlace (G j).F, (Place.inf v).weight *
        (main1308 Q W κ ε (v.embedding.comp (G j).ι) + (P v - c))) + B := by
  intro J₀ c N P
  have hn (v : FinPlace K) :
      c - N v = J₀ p - thermal1308 Q pp P₀ U S off G Y hne D₀ α β δ κ j hj v := by
    unfold c N
    rw [Mean.sub,Mean.const,sub_sub_sub_cancel_right]
    rfl
  have hp (v : InfinitePlace (G j).F) :
      P v - c = between1308 Q pp P₀ U S off G Y hne W R D₀ α β δ H κ j hj v p := by
    unfold P c
    rw [sub_sub_sub_cancel_right]
    rfl
  simp_rw [hn,hp]
  exact h


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.original1310
#print axioms Erdos366.Skeleton.Neutral.center1310
