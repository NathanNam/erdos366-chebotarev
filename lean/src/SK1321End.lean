import SK1320End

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


variable [IsGalois ℚ K]

def centered1321 (κ : ℝ) (i : (L₀).ι) :=
  total1320 Q pp P₀ U S off W R D₀ Z₀ v₀ α β δ H τ κ i -
    subtraction1311 Q pp P₀ U S off (L₀) i.1

include he hc in
theorem uniform1321
    (hM : ∀ i, mode1178 Q i = true → (U i).d = 1)
    (hu : ∀ i, (U i).cut = (given1256 Q i).cut)
    (hx : ∀ i z, ((U i).x z:K) / ((U i).d:K) = arg1162 (A i.1.1) i.1.2 z)
    (κ : ℝ) (g : (K →+* ℂ) → ℝ)
    (ht : ∀ τ : K →+* ℂ, ∀ᶠ i in (L₀).U,
      centered1321 Q pp P₀ U S off W R D₀ Z₀ v₀ α β δ H τ κ i ≤ g τ) :
    ∀ᶠ j in Z₀.U, ∀ v : InfinitePlace (G (Z₀.b j)).F,
      arch1312 Q pp P₀ U S off G Y hne W R D₀ Z₀ v₀ α β δ H κ j v ≤
        g (v.embedding.comp (G (Z₀.b j)).ι) := by
  have ht' : ∀ᶠ i in (L₀).U, ∀ τ : K →+* ℂ,
      centered1321 Q pp P₀ U S off W R D₀ Z₀ v₀ α β δ H τ κ i ≤ g τ :=
    eventually_all.mpr ht
  have hf := (eventually_tensor (L₀).u (LocalModel.U (L₀).B)).mp ht'
  filter_upwards [hf] with j hj v
  obtain ⟨k,hk⟩ := hj.exists
  have hz := base1320 Q pp P₀ U S off G Y he hc hne W R D₀ Z₀ v₀ α β δ H hM hu hx κ (j,k) v
  exact (congrArg (· - subtraction1311 Q pp P₀ U S off (L₀) j) hz).le.trans
    (hk (v.embedding.comp (G (Z₀.b j)).ι))

include he hc in
theorem weighted1321
    (hM : ∀ i, mode1178 Q i = true → (U i).d = 1)
    (hu : ∀ i, (U i).cut = (given1256 Q i).cut)
    (hx : ∀ i z, ((U i).x z:K) / ((U i).d:K) = arg1162 (A i.1.1) i.1.2 z)
    (κ ε : ℝ) (f : InfinitePlace K → ℝ)
    (ht : ∀ τ : K →+* ℂ, ∀ᶠ i in (L₀).U,
      main1308 Q W κ ε τ +
        (centered1321 Q pp P₀ U S off W R D₀ Z₀ v₀ α β δ H τ κ i -
          cold1312 Q pp P₀ U S off G Y hne D₀ Z₀ v₀ α β δ i.1) ≤ f (InfinitePlace.mk τ)) :
    ∀ᶠ j in Z₀.U,
      (∑ v : InfinitePlace (G (Z₀.b j)).F, (Place.inf v).weight *
        (main1308 Q W κ ε (v.embedding.comp (G (Z₀.b j)).ι) +
          (arch1312 Q pp P₀ U S off G Y hne W R D₀ Z₀ v₀ α β δ H κ j v -
          cold1312 Q pp P₀ U S off G Y hne D₀ Z₀ v₀ α β δ j))) ≤
      ∑ v : InfinitePlace K, (Place.inf v).weight * f v := by
  have ht' := eventually_all.mpr ht
  have hf := (eventually_tensor (L₀).u (LocalModel.U (L₀).B)).mp ht'
  filter_upwards [hf] with j hj
  obtain ⟨k,hk⟩ := hj.exists
  rw [← descend1187 (G (Z₀.b j)).ι f]
  refine sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (Place.inf v).weight_pos.le
  have hz := base1320 Q pp P₀ U S off G Y he hc hne W R D₀ Z₀ v₀ α β δ H hM hu hx κ (j,k) v
  have heq : arch1312 Q pp P₀ U S off G Y hne W R D₀ Z₀ v₀ α β δ H κ j v =
      centered1321 Q pp P₀ U S off W R D₀ Z₀ v₀ α β δ H (v.embedding.comp (G (Z₀.b j)).ι) κ (j,k) :=
    congrArg (· - subtraction1311 Q pp P₀ U S off (L₀) j) hz
  rw [heq]
  exact hk _


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.centered1321
#print axioms Erdos366.Skeleton.Neutral.uniform1321
#print axioms Erdos366.Skeleton.Neutral.weighted1321
