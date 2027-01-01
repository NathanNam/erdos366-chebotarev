import SK1370End
import SK1175End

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

theorem conditional1371 (V : Finset (FinPlace K))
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
    let g := fun z : Z₀.Z v κ₀ => value1365 Q U (a:=a) α δ κ₀ none (Z₀.thermalLab hk z)
    let f := local1312 Q pp P₀ U S off G Y hne D₀ Z₀ v₀ α β δ κ₀ v
    Mean.Bdd g ∧ ∀ᶠ j in Z₀.U,
      |(A₀).mean v _ (f j) - Z₀.mean v κ₀ g| ≤ ε := by
  have hr := support1370 Q pp P₀ U hne D₀ Z₀ v₀ α β κ₀ V hu hx hs hM hp ha hk
  filter_upwards [hr] with off h₁
  filter_upwards [h₁] with δ h₂ v hv ε hε
  have hε' := half_pos hε
  filter_upwards [h₂ v hv (ε/2) hε'] with S hS m G Y he hc g f
  have hb : ∀ z : ∀ i, (A₀).Ω v (κ₀ / Z₀.b i), ∃ b : ℝ, ∀ᶠ i in Z₀.U, |f i (z i)| ≤ b := by
    intro z
    obtain ⟨e,_,h⟩ := hS G Y he hc z
    exact ⟨_,h.abs.eventually (ge_mem_nhds (lt_add_one _))⟩
  have hg : ∀ z : Z₀.Z v κ₀, ∀ η : ℝ, 0 < η →
      ∀ᶠ j in Z₀.U, |f j (Z₀.pr z j) - g z| ≤ ε/2 + η := by
    intro z η hη
    obtain ⟨e,hb',h⟩ := hS G Y he hc (Z₀.pr z)
    rw [population1234 Z₀ hk z] at h
    have e₁ : Tendsto (fun i => f i (Z₀.pr z i) - g z) Z₀.U (𝓝 (g z + e - g z)) :=
      h.sub_const _
    rw [add_sub_cancel_left] at e₁
    exact e₁.abs.eventually (ge_mem_nhds (lt_of_le_of_lt hb' (lt_add_of_pos_right _ hη)))
  obtain ⟨bg,bm⟩ := means1175 Z₀ f hb g (ε/2) hg
  exact ⟨bg,by simpa only [add_halves] using bm (ε/2) hε'⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.conditional1371
