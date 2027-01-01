import SK1384End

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

theorem move1385 (M : ScaledModel v κ) (θ : Option (InfinitePlace K)) (i : Fin n)
    (hδ : 0 ≤ δ) :
    |value1162 M (A i) a (raise1259 Q κ₀ δ θ i) -
      value1162 M (A i) a (raise1259 Q κ₀ 0 θ i)| ≤ δ * capacity1384 (A i) := by
  let x := raise1259 Q κ₀ δ θ i
  let y := raise1259 Q κ₀ 0 θ i
  obtain ⟨p,_⟩ := choose1190 (A i) a
  rw [abs_le,neg_le]
  constructor
  · rw [neg_sub]
    apply change1384 M p y x δ hδ
    intro j
    unfold y x raise1259
    cases Q.r i j <;> dsimp <;> linarith
  apply change1384 M p x y δ hδ
  intro j
  unfold y x raise1259
  cases Q.r i j <;> dsimp <;> linarith

theorem follow1385 (T : Test1162 K) (f : ℝ → ℝ)
    (h : ∀ δ : ℝ, 0 ≤ δ → |f δ - f 0| ≤ δ * capacity1384 T) :
    Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := by
  have hl : Tendsto (fun δ : ℝ => δ * capacity1384 T) (𝓝[>] 0) (𝓝 0) := by
    have hδ : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hδ.mul_const (capacity1384 T)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hl
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  rw [Real.norm_eq_abs]
  exact h δ (le_of_lt hδ)

theorem means1385 (hk : 0 < κ₀) (v : FinPlace K) (i : Fin n) :
    let f := fun δ => Z₀.mean v κ₀ (fun z =>
      value1162 (Z₀.thermalLab hk z) (A i) a (tilt1263 Q κ₀ δ none i))
    Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := by
  intro f
  apply follow1385 (A i)
  intro δ hδ
  unfold f
  rw [← Mean.sub]
  exact (Z₀.mean v κ₀).abs_le fun z => move1385 Q (a:=a) δ κ₀ (Z₀.thermalLab hk z) none i hδ


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.move1385
#print axioms Erdos366.Skeleton.Neutral.follow1385
#print axioms Erdos366.Skeleton.Neutral.means1385
