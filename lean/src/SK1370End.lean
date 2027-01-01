import SK1369End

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

variable [Nonempty P₀]

theorem descend1370 (M : ScaledModel v κ) (f : M.I → ℝ) (x : ℝ)
    (h : Asymptotic.mk M.U (fun j => f j.1) = Asymptotic.const M.U x) :
    Tendsto f M.u (𝓝 x) := by
  intro s hs
  exact (M.eventually_fst (P:=fun i => f i ∈ s)).mp (mk_eq_const.mp h hs)

theorem support1370 (V : Finset (FinPlace K))
    (hu : ∀ i, (U i).cut = (given1256 Q i).cut)
    (hx : ∀ i z, ((U i).x z:K) / ((U i).d:K) = arg1162 (A i.1.1) i.1.2 z)
    (hs : ∀ i v, v ∉ V → (v : FinPlace K).abv ((U i).d:K) = 1)
    (hM : ∀ i, mode1178 Q i = true → (U i).d = 1)
    (hp : ∀ i, starts1190 (A i) a (pp i))
    (ha : -a ≤ β) (hk : 0 < κ₀) :
    ∀ᶠ off : ℝ in atBot, ∀ᶠ δ : ℝ in 𝓝[>] 0,
    ∀ (v : FinPlace K), v.resPrime ∈ P₀ →
    ∀ ε : ℝ, 0 < ε →
    ∀ᶠ S : ℝ in atTop,
    ∀ {m : ℕ} (G : ∀ j, Roots1292 K P₀ m j)
      (Y : ∀ j, Rig (G j).F (bundle1279 Q pp P₀ U j) (coords1262 Q)),
    (∀ j, (Y j).env = env1276 Q pp U (letters996 P₀ j)) →
    (∀ j, (Y j).coeff = array1279 Q pp P₀ U j (G j).w (G j).ι) →
    ∀ z : ∀ i, (A₀).Ω v (κ₀ / Z₀.b i),
    ∃ e : ℝ, |e| ≤ ε ∧
      Tendsto (fun i => local1312 Q pp P₀ U S off G Y hne D₀ Z₀ v₀ α β δ κ₀ v i (z i))
        Z₀.U (𝓝 (value1365 Q U (a:=a) α δ κ₀ none (support1234 Z₀ hk z) + e)) := by
  have hr := uniform1369 Q pp P₀ U hne D₀ Z₀ α β κ₀ V hu hx hs hM hp ha
  filter_upwards [hr] with off h₁
  filter_upwards [h₁] with δ h₂ v hv ε hε
  filter_upwards [h₂ v hv κ₀ (.inr rfl) ε hε] with S hS m G Y he hc z
  obtain ⟨e,hb,h⟩ := hS G Y he hc (fun i => κ₀ / Z₀.b i)
    (fun i => div_pos hk (Z₀.b_pos_real i))
    (by simp only [Z₀.thermal_bt]; exact tendsto_const_nhds) (fun _ => Z₀.thermal_bt κ₀) z
  refine ⟨e,hb,?_⟩
  simp only [support1312 Q pp P₀ U S off G Y hne D₀ Z₀ v₀ α β δ hk z]
  exact descend1370 (support1234 Z₀ hk z) _ _ h


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.descend1370
#print axioms Erdos366.Skeleton.Neutral.support1370
