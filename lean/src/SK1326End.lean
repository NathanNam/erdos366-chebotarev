import SK1325End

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

variable {t : Z₀.I → ℝ} (ht : ∀ i, 0 < t i)
    (hlim : Tendsto (fun i => (Z₀.b i:ℝ) * t i) Z₀.U (𝓝 κ))
    (hfix : 0 < κ → ∀ i, (Z₀.b i:ℝ) * t i = κ)
    (z : ∀ i, (system196 D₀ (algebraMap K (AlgebraicClosure K)) (embedding196 K)).Ω v (t i))
local notation "N" => levels1276 Q u


def stage1326 : ScaledModel v κ :=
  ScaledModel.ofPrices v κ ((A₀).arena.emb.comp (algebraMap K Ω)) (A₀).hasQbar Z₀.U
    (fun j => (A₀).lab (z j)) (fun j => Z₀.b j) t
    Z₀.b_pos_real ht Z₀.tendsto_b_real hlim hfix (fun j => (A₀).av_base (ht j) (z j))

local notation "L₀" => stage1326 D₀ Z₀ ht hlim hfix z

def train1326 (k : Fin (N+1)) (i : col1276 Q u) (s : Z₀.I) :=
  let r := PowerPrice.extend (bundle1279 Q pp P₀ U (Z₀.b s))
    (PowerPrice.wt (initial1263 Q δ S) (Z₀.b s)) 0
  roots1098 (levels1276 Q) (A₀).arena (fun u => freq1186 (Q.c u))
    (fun u => start1162 (Q.c u) S) S (Z₀.b s) 0 r
    (fee1106 (n:=last999 (Z₀.b s)) (D:=col1276 Q) (fun _ => 1) α (Z₀.b s)) u i k

def space1326 (u : Fin Q.k) (j : (L₀).ι) :=
  row1325 Q P₀ S u (L₀) (A₀).arena.emb (fun _ => sample1254 pp)
    (fun _ x l => (pp l).pr (x l)) (train1326 Q pp P₀ U S D₀ Z₀ α δ u) j

def pull1326 (u : Fin Q.k) (j : (L₀).ι) (x : bundle1279 Q pp P₀ U (Z₀.b j.1)) :=
  (x.1.1, fun l : Fin (levels1276 Q u+1) × col1276 Q u => x.2 u l.2 l.1)

omit [Nonempty P₀] in
theorem whole1326 (j : (L₀).ι) :
    heads1322 Q pp P₀ U S G D₀ α δ (Z₀.b j.1) ((A₀).lab (z j.1)) =
      ∑ h : Fin Q.k, (space1326 Q pp P₀ U S D₀ Z₀ α δ ht hlim hfix z h j).comap
        (pull1326 Q pp P₀ U D₀ Z₀ ht hlim hfix z h j) := by
  unfold heads1322
  dsimp only
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun h _ => ?_
  exact match1325 Q pp P₀ U (Z₀.b j.1) S G h (L₀) (A₀).arena.emb
    (fun _ => sample1254 pp) (fun _ x l => (pp l).pr (x l))
    (train1326 Q pp P₀ U S D₀ Z₀ α δ h) j
    (pull1326 Q pp P₀ U D₀ Z₀ ht hlim hfix z h j)
    (fun _ => rfl) (fun _ _ _ => rfl) rfl


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.stage1326
#print axioms Erdos366.Skeleton.Neutral.train1326
#print axioms Erdos366.Skeleton.Neutral.space1326
#print axioms Erdos366.Skeleton.Neutral.pull1326
#print axioms Erdos366.Skeleton.Neutral.whole1326
