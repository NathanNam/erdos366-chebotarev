import SK1351End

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

def series1352 (j : ℕ) (p : ∀ i, coords1262 Q i → D₀.r.field)
    (s : Ordinary1178 Q) (z : orig1270 Q pp P₀ U j) :=
  let η : K →+* D₀.r.field := (A₀).arena.emb.comp (algebraMap K Ω)
  let word : letters996 P₀ j → D₀.r.field := fun x => (A₀).arena.emb (symbol996 P₀ j Ω x)
  p s (pick1261 (mode1178 Q s) 0) * η ((U s).x ((pp s.1.1).pr (z.1 s.1.1))) +
  p s (pick1261 (mode1178 Q s) 1) * η ((U s).d : K) * (∑ i, word ((z.2 s).1 i)) +
  p s (pick1261 (mode1178 Q s) 2) * word ((z.2 s).2 0)


def ordinary1352 (j : ℕ) (t : ∀ i, coords1262 Q i → D₀.r.field)
    (p : PriceAt D₀.r.field) :=
  ∑ s, (finite991 p.lab (series1352 Q pp P₀ U D₀ j t s) (last999 j)).atSite
    (position1275 Q (a:=a) S 0 s)

theorem forget1352 (j : ℕ) (t : ∀ i, coords1262 Q i → D₀.r.field)
    (p : PriceAt D₀.r.field) :
    (∑ s, (finite991 p.lab (series1318 Q pp P₀ U D₀ j t s) (last999 j)).atSite
      (position1275 Q (a:=a) S 0 s)) =
    (ordinary1352 Q pp P₀ U S D₀ j t p).comap
      (Prod.fst : bundle1279 Q pp P₀ U j → orig1270 Q pp P₀ U j) := by
  rw [ordinary1352,Body.comap_sum]
  refine sum_congr rfl fun i _ => ?_
  erw [Leg.comap_atSite,finiteComap1166]
  rfl

theorem installed1352 :
    ∀ᶠ s : ℝ in atTop, ∀ (off β : ℝ), -a ≤ β →
    ∀ (j : ℕ) (t : ∀ i, coords1262 Q i → D₀.r.field) (p : PriceAt D₀.r.field)
      (w : ∀ i, Body p.lab (sample1254 pp × letters1350 Q (letters996 P₀ j) i)),
    let X := letters996 P₀ j
    let b := ordinary1352 Q pp P₀ U s D₀ j t p
    (Body.view p.lab (installedView1278 Q pp U X s off β) +
     ((∑ i, (finite991 p.lab (series1318 Q pp P₀ U D₀ j t i) (last999 j)).atSite
      (position1275 Q (a:=a) s 0 i)) + attach1351 Q pp U X p.lab w)).cost (env1276 Q pp U X) =
       (stacked1351 Q pp U X s off p.lab b w).cost (env1350 Q pp U X) := by
  filter_upwards [jointInstall1278 Q pp U] with s hs off β ha j t p w X b
  erw [(hs X off β ha).2.2.2.2 p.lab _,forget1352 Q pp P₀ U s D₀ j t p]
  exact cost1351 Q pp U X s off p.lab b w


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.series1352
#print axioms Erdos366.Skeleton.Neutral.ordinary1352
#print axioms Erdos366.Skeleton.Neutral.forget1352
#print axioms Erdos366.Skeleton.Neutral.installed1352
