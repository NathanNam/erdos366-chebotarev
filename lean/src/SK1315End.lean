import SK1314End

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
local notation "L₀" => Z₀.coldLab v₀

def project1315 (j : ℕ) (x : bundle1279 Q pp P₀ U j) (t : Fin n) :=
  (pp t).pr (x.1.1 t)

def map1315 (j : (L₀).ι) (x : bundle1279 Q pp P₀ U (Z₀.b j.1)) :=
  let data := signal1162 (Q.c u) (algebraMap K Ω)
  (assignment1034 (fun k : Fin (Q.c u).n × col1276 Q u => data k.1 k.2)
    (project1315 Q pp P₀ U (Z₀.b j.1) x),
    fun z : Fin ((Q.c u).n+1) × col1276 Q u => x.2 u z.2 z.1)

def physical1315 (κ : ℝ) (j : (L₀).ι) (v : InfinitePlace (G (Z₀.b j.1)).F) :=
  let b := Z₀.b j.1
  let φ := v.embedding.comp (G b).ι
  let A₁ := system196 D₀ (G b).ι ((embedding196 K).comp (G b).σ)
  (box1167 ((L₀).series.lab j) b
    (input1167 (W φ u) (R φ u) (G b).ι (edge1313 Q pp P₀ U u b)
      (sample1307 Q pp P₀ U G b u) (mirror1307 Q pp P₀ U G b v u) A₁.arena.emb
      (A₁.arena.x (state1307 Q pp P₀ U S G W α δ H κ b v)))).atSite (up (S^2))

variable [IsGalois ℚ K]
def model1315 (κ : ℝ) :=
  let L := L₀
  let σ : Ω →+* L.B := (A₀).arena.emb
  let N := (Q.c u).n
  let D := Fin (Q.c u).m
  let data := signal1162 (Q.c u) (algebraMap K Ω)
  let X : L.ι → Type := fun _ => values1035 data
  let g := fun (k : Fin N) (i : D) (v' : values1035 data) => v'.val (k,i)
  let proj := fun _ : L.ι => (id : values1035 data → values1035 data)
  let d := fun (_ : D) (j : L.ι) => Fintype.card D * ((Z₀.b j.1)^2-1)
  let slots := fun j => edge1075 (W τ u) (edge1313 Q pp P₀ U u (Z₀.b j))
  let prices := fun j => placed1314 Q pp P₀ U S W α δ H τ κ (Z₀.b j)
  let z : L.I → edgeVars1286 Q u → L.B := fun j => draw1055 Z₀ slots prices j ∘ some
  let gate : L.I → L.B := fun j => draw1055 Z₀ slots prices j none
  let n₀ := fun i => letter998 (X:=X) P₀ Ω σ (Fin (N+1) × D) (Fin.last N,i) false
  let direct := fun (k : Fin N) i => component1018 P₀ σ proj (k.castSucc,i) (g k i) (RingHom.id Ω) false
  let other := fun (k : Fin N) i => component1018 P₀ σ proj (k.castSucc,i) (g k i) (lift1189 τ) true
  let out := result1058 (ps:=(R τ u).ps) (σ.comp (algebraMap K Ω)) z gate direct other n₀
  let q := fun j => ∑ i, (finite991 (L.series.lab j) (fun s => z j.1 ((W τ u).e i) * out i j s) (d i j)).atSite (up (S^2))
  q

theorem box1315 (κ : ℝ) (j : (L₀).ι) (v : InfinitePlace (G (Z₀.b j.1)).F) :
    physical1315 Q pp P₀ U S G W R D₀ Z₀ v₀ α δ H u κ j v =
      (model1315 Q pp P₀ U S W R D₀ Z₀ v₀ α δ H
        (v.embedding.comp (G (Z₀.b j.1)).ι) u κ j).comap (map1315 Q pp P₀ U D₀ Z₀ v₀ u j) := by
  let b := Z₀.b j.1
  let φ := v.embedding.comp (G b).ι
  let f := fun (x : ∀ t, (A t).X) k i => signal1162 (Q.c u) (RingHom.id K) k i x
  let z := fun i => (A₀).arena.x (placed1314 Q pp P₀ U S W α δ H φ κ (Z₀.b i))
  unfold physical1315 model1315
  dsimp only
  erw [box1167, Leg.place_sum, Body.comap_sum]
  refine sum_congr rfl fun i _ => ?_
  erw [Leg.comap_atSite,finiteComap1166]
  apply congrArg (fun w => (finite991 ((L₀).series.lab j) w
    (Fintype.card (col1276 Q u) * (b^2-1))).atSite (up (S^2)))
  funext x
  exact input1189 (G b).ι (G b).σ (G b).comp v.embedding P₀ v₀ Z₀ (A₀).arena.emb
    (W φ u) (R φ u) f (fun i => edge1313 Q pp P₀ U u (Z₀.b i)) z
    j (G b).w (G b).hw (G b).matchRoot (project1315 Q pp P₀ U b x) (x.2 u) i


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.project1315
#print axioms Erdos366.Skeleton.Neutral.map1315
#print axioms Erdos366.Skeleton.Neutral.physical1315
#print axioms Erdos366.Skeleton.Neutral.model1315
#print axioms Erdos366.Skeleton.Neutral.box1315
