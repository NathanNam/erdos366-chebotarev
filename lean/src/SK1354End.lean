import SK1353End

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

def simple1354 (p : ∀ _ : Z₀.I, ∀ j, coords1262 Q j → D₀.r.field) (k : (L₀).ι) :=
  ordinary1352 Q pp P₀ U S D₀ (Z₀.b k.1) (p k.1) ((A₀).lab (z k.1))

variable [Nonempty P₀]

include he hc in
theorem original1354
    (hM : ∀ i, mode1178 Q i = true → (U i).d = 1)
    (hu : ∀ i, (U i).cut = (given1256 Q i).cut)
    (hx : ∀ i z, ((U i).x z:K) / ((U i).d:K) = arg1162 (A i.1.1) i.1.2 z)
    : ∀ᶠ s : ℝ in atTop, ∀ (α δ off β : ℝ), -a ≤ β → ∀ (v : FinPlace K),
    ∀ (κ : ℝ) (t : Z₀.I → ℝ) (ht : ∀ i, 0 < t i)
      (hlim : Tendsto (fun i => (Z₀.b i:ℝ) * t i) Z₀.U (𝓝 κ))
      (hfix : 0 < κ → ∀ i, (Z₀.b i:ℝ) * t i = κ)
      (z : ∀ i, (A₀).Ω v (t i)),
    let L := stage1326 D₀ Z₀ ht hlim hfix z
    let p := fun i => amplitudes1322 Q pp P₀ U s D₀ α δ (Z₀.b i)
    let b := simple1354 Q pp P₀ U s D₀ Z₀ ht hlim hfix z p
    let w := fun u => space1326 Q pp P₀ U s D₀ Z₀ α δ ht hlim hfix z u
    Asymptotic.mk L.U (fun k =>
      original1310 Q pp P₀ U s off G Y hne D₀ α β δ (Z₀.b k.1) (Z₀.b_pos k.1)
        ((A₀).lab (z k.1))) =
      (full1353 Q pp P₀ L U s off b w).price := by
  filter_upwards [installed1352 Q pp P₀ U D₀] with s hs α δ off β ha v κ t ht hlim hfix z L p b w
  refine Eq.trans ?_ (joint1353 Q pp P₀ L U s off b w).symm
  apply congrArg (Asymptotic.mk L.U)
  funext k
  have h₁ := split1322 Q pp P₀ U s off G Y he hc hne D₀ α β δ hM hu hx
    (Z₀.b k.1) (Z₀.b_pos k.1) ((A₀).lab (z k.1)) ((A₀).generic_lab (z k.1))
  refine h₁.trans ?_
  erw [whole1326 Q pp P₀ U s G D₀ Z₀ α δ ht hlim hfix z k,add_assoc,add_comm _ (direct1322 Q pp P₀ U s D₀ α δ (Z₀.b k.1) ((A₀).lab (z k.1)))]
  exact hs off β ha (Z₀.b k.1) (p k.1) ((A₀).lab (z k.1)) (fun i => w i k)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.simple1354
#print axioms Erdos366.Skeleton.Neutral.original1354
