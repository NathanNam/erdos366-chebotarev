import SK1378End
import SK1170Limit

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

def tail1379 :=
  remainder1170 (∑ i : {s // modes1297 Q s}, mass1178 Q i.val)
    (Fintype.card (Σ i, col1276 Q i)) α

theorem vanish1379 : Tendsto (tail1379 Q) atTop (𝓝 0) :=
  remainderZero1170 _ _

theorem split1379 (f : Ordinary1178 Q → ℝ) :
    (∑ i, if modes1297 Q i then f i else 0) =
      ∑ i : {s // modes1297 Q s}, f i.val := by
  rw [← sum_filter, sum_subtype _ (p:=modes1297 Q) (by simp) f]

theorem penalty1379 (R₀ : ℝ) (hu : ∀ i, (U i).cut = (given1256 Q i).cut) :
    Tendsto (fun s => error1297 Q U s α R₀) atTop (𝓝 (fixed1377 Q α + tail1379 Q α)) := by
  have h := debitLimit1170 R₀ α (fun i : {s // modes1297 Q s} => mass1178 Q i.val)
    (head1297 Q) (fun i => div_pos (Sector.mass_pos _) (band1178 Q i.val).pos)
    (fun j => div_pos (Sector.mass_pos _) (positive1186 (Q.c j.1) 0 j.2))
  have h₁ : ∑ i, rebate1374 Q α i = ∑ i : {s // modes1297 Q s},
      mass1178 Q i.val * (α + (1 - eulerMascheroniConstant)/2) := by
    rw [← split1379 Q (fun i => mass1178 Q i * (α + (1 - eulerMascheroniConstant)/2))]
    refine sum_congr rfl fun i _ => ?_
    by_cases hm : mode1178 Q i = true <;> simp [rebate1374,effective1288,modes1297,hm]
  unfold error1297 fixed1377
  rw [matching1298 Q U (fun i => congrArg Cut.I (hu i)),h₁]
  simp only [split1379]
  exact h


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tail1379
#print axioms Erdos366.Skeleton.Neutral.vanish1379
#print axioms Erdos366.Skeleton.Neutral.split1379
#print axioms Erdos366.Skeleton.Neutral.penalty1379
