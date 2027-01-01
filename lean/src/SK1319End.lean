import SK1318End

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


abbrev slots1319 (j : ℕ) :=
  some ∘ aux1106 (D:=col1276 Q) (n:=last999 j)
    (J:=vars1291 Q pp P₀ U j) (levels1276 Q)

def controls1319 (κ : ℝ) (j : ℕ) : ∀ s, coords1262 Q s → D₀.r.field :=
  sig ((A₀).arena.x (placed1314 Q pp P₀ U S W α δ H τ κ j) ∘ slots1319 Q pp P₀ U j)

omit [Nonempty P₀] in
theorem zero1319 (κ : ℝ) (j : ℕ)
    (hu : ∀ i, (U i).cut = (given1256 Q i).cut)
    (s : Ordinary1178 Q) (k : Fin (Nat.card (bundle1279 Q pp P₀ U j))) :
    placed1314 Q pp P₀ U S W α δ H τ κ j (slots1319 Q pp P₀ U j (.inr (s,k))) = 0 := by
  have hm := matching1298 Q U (fun i => congrArg Cut.I (hu i))
  unfold placed1314 shift1313 radius1291
  rw [hm]
  change (0:ℝ) + κ / j * (mixedRadius1176 (modes1297 Q)
    (radii1177 (arg1178 Q Unit) (temp1178 Q) (mode1178 Q) (denominators1263 Q U)
      (bound1178 Q) τ) (mass1178 Q) (α+1/2) j (.inr (s,k)) +
    j * auxPay1173 (ι:=coords1262 Q) (modes1297 Q) (mass1178 Q)
      (α+1/2) j (bundle1279 Q pp P₀ U j) (.inr (s,k))) = 0
  by_cases hs : modes1297 Q s <;> simp [mixedRadius1176,auxPay1173,PowerPrice.extend,masked1172,hs,charges]

def body1319 (κ : ℝ) (i : Z₀.I) :=
  let j := Z₀.b i
  let p := (A₀).lab (Z₀.cold v₀ i)
  let t := controls1319 Q pp P₀ U S W D₀ α δ H τ κ j
  ∑ s, (finite991 p.lab (series1318 Q pp P₀ U D₀ j t s) (last999 j)).atSite
    (position1275 Q (a:=a) S 0 s)

include hc in
theorem restrict1319
    (hM : ∀ i, mode1178 Q i = true → (U i).d = 1)
    (hu : ∀ i, (U i).cut = (given1256 Q i).cut)
    (hx : ∀ i z, ((U i).x z:K) / ((U i).d:K) = arg1162 (A i.1.1) i.1.2 z)
    (κ : ℝ) (i : Z₀.I) (v : InfinitePlace (G (Z₀.b i)).F) :
    ordinary1316 Q pp P₀ U S off G Y hne W D₀ Z₀ v₀ α β δ H κ i v =
    body1319 Q pp P₀ U S W D₀ Z₀ v₀ α δ H (v.embedding.comp (G (Z₀.b i)).ι) κ i := by
  let j := Z₀.b i
  let φ := v.embedding.comp (G j).ι
  let p := (A₀).lab (Z₀.cold v₀ i)
  let A₁ := system196 D₀ (G j).ι ((embedding196 K).comp (G j).σ)
  let w := placed1314 Q pp P₀ U S W α δ H φ κ j
  let t := controls1319 Q pp P₀ U S W D₀ α δ H φ κ j
  have hg : A₁.arena.Generic p := (A₀).generic_lab (Z₀.cold v₀ i)
  have hs := size1281 Q pp P₀ U j (Classical.arbitrary P₀) hne
  unfold ordinary1316 auxBody1155 body1319
  dsimp only
  refine sum_congr rfl fun s _ => ?_
  have h := auxLeg1159 (Y j) j (Z₀.b_pos i) hs (slots1319 Q pp P₀ U j)
    A₁.arena p w 0 hg (fun _ => rfl) (zero1319 Q pp P₀ U S W α δ H φ κ j hu) s
  have a₀ : sig (A₁.arena.x w ∘ slots1319 Q pp P₀ U j) = t := rfl
  erw [a₀,ordinary1318 Q pp P₀ U G Y hc D₀ hM hu hx j t s,zero1086] at h
  exact congrArg (fun z => z.atSite (position1275 Q (a:=a) S 0 s)) h


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.slots1319
#print axioms Erdos366.Skeleton.Neutral.controls1319
#print axioms Erdos366.Skeleton.Neutral.zero1319
#print axioms Erdos366.Skeleton.Neutral.body1319
#print axioms Erdos366.Skeleton.Neutral.restrict1319
