import SK1321End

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


def amplitudes1322 (j : ℕ) : ∀ s, coords1262 Q s → D₀.r.field :=
  sig ((A₀).arena.x (clean1298 Q pp P₀ U j S α δ) ∘
    aux1106 (D:=col1276 Q) (n:=last999 j) (levels1276 Q))

def direct1322 (j : ℕ) (p : PriceAt D₀.r.field) :=
  let t := amplitudes1322 Q pp P₀ U S D₀ α δ j
  ∑ s, (finite991 p.lab (series1318 Q pp P₀ U D₀ j t s) (last999 j)).atSite
    (position1275 Q (a:=a) S 0 s)

def heads1322 (j : ℕ) (p : PriceAt D₀.r.field) :=
  let Y₀ := PowerPrice.extend (bundle1279 Q pp P₀ U j)
    (PowerPrice.wt (initial1263 Q δ S) j) 0
  let s := fun a i k z => (G j).σ (sample1307 Q pp P₀ U G j a i k z)
  let t := eval1107 (D:=col1276 Q) (levels1276 Q) s (A₀).arena (last999 j)
    (fun u => freq1186 (Q.c u)) (fun u => start1162 (Q.c u) S)
    S j Y₀ (fun _ => 1) α
  ∑ e, (finite991 p.lab (t e) (last999 j)).atSite (up (S^2))

include he hc in
theorem split1322
    (hM : ∀ i, mode1178 Q i = true → (U i).d = 1)
    (hu : ∀ i, (U i).cut = (given1256 Q i).cut)
    (hx : ∀ i z, ((U i).x z:K) / ((U i).d:K) = arg1162 (A i.1.1) i.1.2 z)
    (j : ℕ) (hj : 0 < j) (p : PriceAt D₀.r.field) (hp : (A₀).arena.Generic p) :
    original1310 Q pp P₀ U S off G Y hne D₀ α β δ j hj p =
      (Body.view p.lab (installedView1278 Q pp U (letters996 P₀ j) S off β) +
        heads1322 Q pp P₀ U S G D₀ α δ j p +
        direct1322 Q pp P₀ U S D₀ α δ j p).cost (env1276 Q pp U (letters996 P₀ j)) := by
  dsimp only [original1310, trial1297, sumTrial1296]
  rw [joint1160,cut1173]
  let s := fun a i k z => (G j).σ (sample1307 Q pp P₀ U G j a i k z)
  have hi : ∀ a i k z, IsIntegral ℤ (s a i k z) := fun a i k z =>
    IsIntegral.map (G j).σ.toIntAlgHom
      (integral1145 P₀ j (G j).w (G j).hw (lift1280 Q pp P₀ U j (G j).ι)
        (allIntegral1296 Q pp P₀ U G j) a i k z)
  have h := convert1172 (mapped332 (Y j) (G j).σ) j hj
    (size1281 Q pp P₀ U j (Classical.arbitrary P₀) hne)
    (levels1276 Q) s hi (A₀).arena p (fun u => freq1186 (Q.c u))
    (fun u => start1162 (Q.c u) S) S (fun _ => 1) α (initial1263 Q δ S)
    _ (separated1296 Q pp P₀ U S off β j) (position1275 Q (a:=a) S 0) hp 0 (fun _ => rfl)
  refine h.trans ?_
  dsimp only [frozen1172,heads1322,direct1322]
  rw [← he]
  refine congrArg (fun z : Body p.lab (bundle1279 Q pp P₀ U j) => z.cost (Y j).env) ?_
  refine congrArg₂ (· + ·) (congrArg (Body.view p.lab _ + ·) ?_) ?_
  · refine sum_congr rfl fun i _ => ?_
    erw [zero1086]
    rfl
  · refine sum_congr rfl fun i _ => ?_
    erw [zero1086]
    have hsig := ordinary1318 Q pp P₀ U G Y hc D₀ hM hu hx j
      (amplitudes1322 Q pp P₀ U S D₀ α δ j) i
    exact congrArg (fun w => (finite991 p.lab w (last999 j)).atSite
      (position1275 Q (a:=a) S 0 i)) hsig


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.amplitudes1322
#print axioms Erdos366.Skeleton.Neutral.direct1322
#print axioms Erdos366.Skeleton.Neutral.heads1322
#print axioms Erdos366.Skeleton.Neutral.split1322
