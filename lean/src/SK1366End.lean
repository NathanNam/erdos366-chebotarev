import SK1365End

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

def slot1366 (i : labels1262 Q) : space1313 Q pp P₀ U b :=
  aux1106 (D:=col1276 Q) (n:=last999 b) (J:=vars1291 Q pp P₀ U b) (levels1276 Q) (.inl i)

theorem clean1366 (i : Ordinary1178 Q) (j : coords1262 Q i) :
    clean1298 Q pp P₀ U b S α δ (slot1366 Q pp P₀ U b ⟨i,j⟩) =
      scores1263 Q U (arg1178 Q Unit) κ₀ α δ S none i j / b := by
  rfl

theorem placed1366 (hu : ∀ i, (U i).cut = (given1256 Q i).cut)
    (hb : 0 < b) (i : Ordinary1178 Q) (j : coords1262 Q i) :
    placed1314 Q pp P₀ U S W α δ H τ κ₀ b (some (slot1366 Q pp P₀ U b ⟨i,j⟩)) =
      scores1263 Q U (arg1178 Q Unit) κ₀ α δ S (some τ) i j / b := by
  have h := (positions1298 Q pp P₀ U b S (W τ) (fun i => congrArg Cut.I (hu i))
    hb τ κ₀ α δ 0 H).2.1 i j
  have he : base1297 Q pp P₀ U S α δ 0 b = clean1298 Q pp P₀ U b S α δ := by
    simpa only [neg_zero,zero_smul,add_zero] using cancel1298 Q pp P₀ U b S α δ 0
  rw [he] at h
  exact h

theorem floor1366 (A : Fin n → Test1162 K) (a S : ℝ) :
    ∃ c : ℝ, ∀ i, c + ((A i).level:ℝ)*S ≤ a := by
  obtain ⟨c,hc⟩ := (Set.finite_range (fun i => a - ((A i).level:ℝ)*S)).bddBelow
  exact ⟨c,fun i => le_sub_iff_add_le.mp (hc (Set.mem_range_self i))⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.slot1366
#print axioms Erdos366.Skeleton.Neutral.clean1366
#print axioms Erdos366.Skeleton.Neutral.placed1366
#print axioms Erdos366.Skeleton.Neutral.floor1366
